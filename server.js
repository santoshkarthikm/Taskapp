// Local task app with Google OIDC (OAuth 2.0 + OpenID Connect).
// Run with: node server.js
const http = require("http");
const tls = require("tls");
const fs = require("fs");
const path = require("path");
const { randomUUID, randomBytes, randomInt, createHash, createHmac, timingSafeEqual } = require("crypto");

// Load .env if present (zero-dependency)
const envPath = path.join(__dirname, ".env");
if (fs.existsSync(envPath)) {
  for (const line of fs.readFileSync(envPath, "utf8").split(/\r?\n/)) {
    const trimmed = line.trim();
    if (!trimmed || trimmed.startsWith("#")) continue;
    const eq = trimmed.indexOf("=");
    if (eq === -1) continue;
    const key = trimmed.slice(0, eq).trim();
    const val = trimmed.slice(eq + 1).trim();
    if (!process.env[key]) process.env[key] = val;
  }
}

const PORT = process.env.PORT || 3000;
const DB_FILE = path.join(__dirname, "tasks.json");
const LINKS_FILE = path.join(__dirname, "links.json");
const PUBLIC_DIR = path.join(__dirname, "public");

const GOOGLE_CLIENT_ID = process.env.GOOGLE_CLIENT_ID || "";
const GOOGLE_CLIENT_SECRET = process.env.GOOGLE_CLIENT_SECRET || "";
const REDIRECT_URI = process.env.REDIRECT_URI || `http://localhost:${PORT}/auth/callback`;
const GMAIL_USER = process.env.GMAIL_USER || "";
const GMAIL_APP_PASSWORD = process.env.GMAIL_APP_PASSWORD || "";
const GEMINI_API_KEY = process.env.GEMINI_API_KEY || "";
const WHATSAPP_TOKEN = process.env.WHATSAPP_TOKEN || "";
const WHATSAPP_PHONE_NUMBER_ID = process.env.WHATSAPP_PHONE_NUMBER_ID || "";
const ADMIN_USERS = (process.env.ADMIN_USERS || "admin")
  .split(",")
  .map((e) => e.trim().toLowerCase())
  .filter(Boolean);
const SSO_SECRET = process.env.SSO_SECRET || base64Url(randomBytes(32));

function isAdmin(id) {
  return Boolean(id && ADMIN_USERS.includes(String(id).trim().toLowerCase()));
}

function adminLog(message) {
  console.log(`[ADMIN] ${new Date().toISOString()} | ${message}`);
}

// Initialize Cloud Firestore if FIREBASE_SERVICE_ACCOUNT_JSON, serviceAccountKey.json, or GOOGLE_APPLICATION_CREDENTIALS is available
let firestore = null;
try {
  const admin = require("firebase-admin");
  const credPath = process.env.GOOGLE_APPLICATION_CREDENTIALS
    ? path.resolve(__dirname, process.env.GOOGLE_APPLICATION_CREDENTIALS)
    : path.join(__dirname, "serviceAccountKey.json");
  if (process.env.FIREBASE_SERVICE_ACCOUNT_JSON) {
    const serviceAccount = JSON.parse(process.env.FIREBASE_SERVICE_ACCOUNT_JSON);
    admin.initializeApp({ credential: admin.credential.cert(serviceAccount) });
    firestore = admin.firestore();
    console.log(`[Firestore] Connected to project: ${serviceAccount.project_id}`);
  } else if (fs.existsSync(credPath)) {
    const serviceAccount = JSON.parse(fs.readFileSync(credPath, "utf8"));
    admin.initializeApp({ credential: admin.credential.cert(serviceAccount) });
    firestore = admin.firestore();
    console.log(`[Firestore] Connected to project: ${serviceAccount.project_id}`);
  } else {
    console.log("[Firestore] No serviceAccountKey.json found; using local JSON files.");
  }
} catch (err) {
  console.log("[Firestore] Unavailable, using local JSON files:", err.message);
}

function signSsoToken(user) {
  const payload = {
    sub: user.userId,
    email: user.email,
    name: user.name || user.email,
    iss: "taskapp",
    iat: Math.floor(Date.now() / 1000),
    exp: Math.floor(Date.now() / 1000) + 300, // 5 minutes
  };
  const data = base64Url(Buffer.from(JSON.stringify(payload)));
  const sig = base64Url(createHmac("sha256", SSO_SECRET).update(data).digest());
  return `${data}.${sig}`;
}

function verifySsoToken(token) {
  if (!token || typeof token !== "string") return null;
  const parts = token.split(".");
  if (parts.length !== 2) return null;
  const [data, sig] = parts;
  const expected = base64Url(createHmac("sha256", SSO_SECRET).update(data).digest());
  const a = Buffer.from(sig);
  const b = Buffer.from(expected);
  if (a.length !== b.length || !timingSafeEqual(a, b)) return null;
  try {
    const payload = JSON.parse(Buffer.from(data.replace(/-/g, "+").replace(/_/g, "/"), "base64").toString("utf8"));
    if (payload.exp < Math.floor(Date.now() / 1000)) return null;
    return payload;
  } catch {
    return null;
  }
}

function sendGmailSmtp(to, subject, text) {
  return new Promise((resolve, reject) => {
    const socket = tls.connect(465, "smtp.gmail.com", { servername: "smtp.gmail.com" });
    let buffer = "";
    let step = 0;

    const sendLine = (line) => socket.write(line + "\r\n");
    const commands = [
      () => sendLine("EHLO localhost"),
      () => sendLine("AUTH LOGIN"),
      () => sendLine(Buffer.from(GMAIL_USER).toString("base64")),
      () => sendLine(Buffer.from(GMAIL_APP_PASSWORD.replace(/\s+/g, "")).toString("base64")),
      () => sendLine(`MAIL FROM:<${GMAIL_USER}>`),
      () => sendLine(`RCPT TO:<${to}>`),
      () => sendLine("DATA"),
      () => {
        const msg = [
          `From: Taskapp <${GMAIL_USER}>`,
          `To: <${to}>`,
          `Subject: ${subject}`,
          "Content-Type: text/plain; charset=utf-8",
          "",
          text,
          ".",
        ].join("\r\n");
        sendLine(msg);
      },
      () => sendLine("QUIT"),
    ];

    socket.on("data", (chunk) => {
      buffer += chunk.toString();
      const lines = buffer.split("\r\n");
      buffer = lines.pop();
      for (const line of lines) {
        if (!line) continue;
        // Wait for final line of multi-line SMTP response (code followed by space)
        if (/^\d{3}-/.test(line)) continue;
        const code = parseInt(line.slice(0, 3), 10);
        if (code >= 400) {
          socket.end();
          return reject(new Error(line));
        }
        if (step < commands.length) {
          commands[step++]();
        } else {
          socket.end();
          resolve();
        }
      }
    });
    socket.on("error", reject);
  });
}
const SESSION_COOKIE = "taskapp_session";
const OAUTH_COOKIE = "taskapp_oauth";

// In-memory session, pending OAuth state, OTP, rate limit, user registry, and message stores
const sessions = new Map();
const pendingAuth = new Map();
const pendingOtps = new Map();
const rateLimits = new Map();
const userRegistry = new Map(); // userId -> { userId, email, name, role, lastSync, location, ip }
const userMessages = new Map(); // userId -> [{ id, from, text, sentAt }]

function recordUserSync(userId, req, extra = {}) {
  if (!userId) return;
  const existing = userRegistry.get(userId) || {
    userId,
    email: userId,
    name: extra.name || userId,
    role: isAdmin(userId) ? "admin" : "user",
    lastSync: null,
    location: null,
    ip: null,
  };
  existing.lastSync = new Date().toISOString();
  existing.ip = getClientIp(req);
  if (extra.location) existing.location = extra.location;
  if (extra.name) existing.name = extra.name;
  userRegistry.set(userId, existing);
}

function checkRateLimit(key, maxRequests, windowMs) {
  const now = Date.now();
  const entry = rateLimits.get(key);
  if (!entry || now > entry.resetAt) {
    rateLimits.set(key, { count: 1, resetAt: now + windowMs });
    return true;
  }
  if (entry.count >= maxRequests) return false;
  entry.count += 1;
  return true;
}

function getClientIp(req) {
  const forwarded = req.headers["x-forwarded-for"];
  return (forwarded ? forwarded.split(",")[0].trim() : req.socket.remoteAddress) || "unknown";
}

function isTaskOverdue(task) {
  if (!task || task.done || !task.dueDate) return false;
  const today = new Date().toISOString().slice(0, 10);
  return task.dueDate < today;
}

async function cleanupOverdueTasks() {
  if (firestore) {
    try {
      const snap = await firestore.collection("tasks").get();
      let deleted = 0;
      const batch = firestore.batch();
      snap.docs.forEach((doc) => {
        if (isTaskOverdue(doc.data())) {
          batch.delete(doc.ref);
          deleted += 1;
        }
      });
      if (deleted > 0) {
        await batch.commit();
        console.log(`[Cleanup] Deleted ${deleted} overdue Firestore task(s).`);
      }
    } catch (e) {
      console.error("[Cleanup Error]", e.message);
    }
    return;
  }
  const tasks = readTasks();
  const kept = tasks.filter((t) => !isTaskOverdue(t));
  const deleted = tasks.length - kept.length;
  if (deleted > 0) {
    writeTasks(kept);
    console.log(`[Cleanup] Deleted ${deleted} overdue local task(s).`);
  }
}

function readTasks() {
  if (!fs.existsSync(DB_FILE)) return [];
  return JSON.parse(fs.readFileSync(DB_FILE, "utf8"));
}
function writeTasks(tasks) {
  fs.writeFileSync(DB_FILE, JSON.stringify(tasks, null, 2));
}
function readLinks() {
  if (!fs.existsSync(LINKS_FILE)) return [];
  return JSON.parse(fs.readFileSync(LINKS_FILE, "utf8"));
}
function writeLinks(links) {
  fs.writeFileSync(LINKS_FILE, JSON.stringify(links, null, 2));
}
function defaultLinksForUser(userId) {
  return [
    { id: randomUUID(), userId, label: "Jewellery ERP", url: "https://jewellery-erp-phi.vercel.app/", category: "App" },
    { id: randomUUID(), userId, label: "Event ERP", url: "https://erp-event-ydwt-me0dj0dxk-santoshkarthikm-9487s-projects.vercel.app", category: "App" },
  ];
}
function parseCookies(req) {
  const cookies = {};
  const header = req.headers.cookie;
  if (!header) return cookies;
  for (const part of header.split(";")) {
    const idx = part.indexOf("=");
    if (idx === -1) continue;
    const key = part.slice(0, idx).trim();
    const val = decodeURIComponent(part.slice(idx + 1).trim());
    cookies[key] = val;
  }
  return cookies;
}
function getSession(req) {
  const sid = parseCookies(req)[SESSION_COOKIE];
  return sid ? sessions.get(sid) || null : null;
}
function send(res, status, body, type = "application/json", extraHeaders = {}) {
  res.writeHead(status, { "Content-Type": type, ...extraHeaders });
  res.end(type === "application/json" ? JSON.stringify(body) : body);
}
function redirect(res, location, extraHeaders = {}) {
  res.writeHead(302, { Location: location, ...extraHeaders });
  res.end();
}
function readBody(req) {
  return new Promise((resolve, reject) => {
    let data = "";
    req.on("data", (c) => (data += c));
    req.on("end", () => {
      try { resolve(data ? JSON.parse(data) : {}); }
      catch (e) { reject(e); }
    });
  });
}
function base64Url(buf) {
  return buf.toString("base64").replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
}
function decodeJwtPayload(jwt) {
  const parts = jwt.split(".");
  if (parts.length !== 3) throw new Error("Invalid ID token");
  const json = Buffer.from(parts[1].replace(/-/g, "+").replace(/_/g, "/"), "base64").toString("utf8");
  return JSON.parse(json);
}

const server = http.createServer(async (req, res) => {
  const url = new URL(req.url, `http://${req.headers.host}`);

  // --- OIDC Auth routes ---
  if (req.method === "GET" && url.pathname === "/auth/login") {
    if (!GOOGLE_CLIENT_ID || !GOOGLE_CLIENT_SECRET) {
      return send(
        res,
        500,
        { error: "Missing GOOGLE_CLIENT_ID or GOOGLE_CLIENT_SECRET. Copy .env.example to .env and fill in your credentials." }
      );
    }
    const state = base64Url(randomBytes(24));
    const codeVerifier = base64Url(randomBytes(32));
    const codeChallenge = base64Url(createHash("sha256").update(codeVerifier).digest());

    pendingAuth.set(state, { codeVerifier, createdAt: Date.now() });

    const params = new URLSearchParams({
      client_id: GOOGLE_CLIENT_ID,
      redirect_uri: REDIRECT_URI,
      response_type: "code",
      scope: "openid email profile",
      state,
      code_challenge: codeChallenge,
      code_challenge_method: "S256",
      prompt: "select_account",
    });

    return redirect(
      res,
      `https://accounts.google.com/o/oauth2/v2/auth?${params.toString()}`,
      { "Set-Cookie": `${OAUTH_COOKIE}=${state}; HttpOnly; SameSite=Lax; Path=/; Max-Age=600` }
    );
  }

  if (req.method === "GET" && url.pathname === "/auth/callback") {
    const code = url.searchParams.get("code");
    const state = url.searchParams.get("state");
    const cookieState = parseCookies(req)[OAUTH_COOKIE];

    if (!code || !state || state !== cookieState || !pendingAuth.has(state)) {
      return send(res, 400, { error: "Invalid or expired OAuth state" });
    }

    const { codeVerifier } = pendingAuth.get(state);
    pendingAuth.delete(state);

    try {
      const tokenRes = await fetch("https://oauth2.googleapis.com/token", {
        method: "POST",
        headers: { "Content-Type": "application/x-www-form-urlencoded" },
        body: new URLSearchParams({
          client_id: GOOGLE_CLIENT_ID,
          client_secret: GOOGLE_CLIENT_SECRET,
          code,
          code_verifier: codeVerifier,
          grant_type: "authorization_code",
          redirect_uri: REDIRECT_URI,
        }),
      });
      const tokens = await tokenRes.json();
      if (!tokenRes.ok || !tokens.id_token) {
        return send(res, 401, { error: "Token exchange failed", details: tokens });
      }

      const claims = decodeJwtPayload(tokens.id_token);
      if (claims.aud !== GOOGLE_CLIENT_ID || !claims.email) {
        return send(res, 401, { error: "Invalid ID token claims" });
      }

      const sessionId = base64Url(randomBytes(32));
      sessions.set(sessionId, {
        userId: claims.email,
        email: claims.email,
        name: claims.name || claims.email,
        picture: claims.picture || null,
      });

      return redirect(res, "/", {
        "Set-Cookie": [
          `${SESSION_COOKIE}=${sessionId}; HttpOnly; SameSite=Lax; Path=/; Max-Age=604800`,
          `${OAUTH_COOKIE}=; HttpOnly; SameSite=Lax; Path=/; Max-Age=0`,
        ],
      });
    } catch (e) {
      return send(res, 500, { error: "Authentication error", message: e.message });
    }
  }

  if (req.method === "POST" && url.pathname === "/auth/logout") {
    const sid = parseCookies(req)[SESSION_COOKIE];
    if (sid) sessions.delete(sid);
    return send(
      res,
      200,
      { ok: true },
      "application/json",
      { "Set-Cookie": `${SESSION_COOKIE}=; HttpOnly; SameSite=Lax; Path=/; Max-Age=0` }
    );
  }

  // --- Email OTP Auth routes ---
  if (req.method === "POST" && url.pathname === "/auth/otp/request") {
    const ip = getClientIp(req);
    if (!checkRateLimit(`otp_req:${ip}`, 5, 10 * 60 * 1000)) {
      return send(res, 429, { error: "Too many OTP requests. Please try again in 10 minutes." });
    }
    try {
      const body = await readBody(req);
      const email = (body.email || "").trim().toLowerCase();
      if (!email || !/^[^\s@]+@[^\s@]+\.[^\s@]+$/.test(email)) {
        return send(res, 400, { error: "Please enter a valid email address" });
      }
      const code = String(randomInt(100000, 1000000));
      pendingOtps.set(email, { code, expiresAt: Date.now() + 5 * 60 * 1000, attempts: 0 });

      if (GMAIL_USER && GMAIL_APP_PASSWORD) {
        try {
          await sendGmailSmtp(
            email,
            "Your Taskapp Sign-In Code",
            `Your 6-digit sign-in code is: ${code}\n\nThis code expires in 5 minutes.`
          );
          return send(res, 200, { ok: true, message: "OTP sent to your email." });
        } catch (err) {
          console.error("[Gmail SMTP Error]", err.message);
          pendingOtps.delete(email);
          return send(res, 502, { error: `Gmail SMTP error: ${err.message}` });
        }
      }

      console.log(`[OTP] Code for ${email}: ${code} (expires in 5 minutes)`);
      return send(res, 200, { ok: true, message: "Gmail SMTP not configured yet. Check your server terminal for the 6-digit code." });
    } catch (e) {
      return send(res, 400, { error: "Invalid request body" });
    }
  }

  if (req.method === "POST" && url.pathname === "/auth/otp/verify") {
    const ip = getClientIp(req);
    if (!checkRateLimit(`otp_verify:${ip}`, 10, 10 * 60 * 1000)) {
      return send(res, 429, { error: "Too many verification attempts. Please try again in 10 minutes." });
    }
    try {
      const body = await readBody(req);
      const email = (body.email || "").trim().toLowerCase();
      const code = String(body.code || "").trim();
      const entry = pendingOtps.get(email);
      if (!entry) return send(res, 400, { error: "No OTP requested for this email" });
      if (Date.now() > entry.expiresAt) {
        pendingOtps.delete(email);
        return send(res, 400, { error: "OTP expired. Please request a new one." });
      }
      entry.attempts += 1;
      if (entry.attempts > 5) {
        pendingOtps.delete(email);
        return send(res, 429, { error: "Too many attempts. Please request a new OTP." });
      }
      if (entry.code !== code) {
        return send(res, 401, { error: "Invalid OTP code" });
      }
      pendingOtps.delete(email);
      const sessionId = base64Url(randomBytes(32));
      sessions.set(sessionId, { userId: email, email, name: email, picture: null });
      return send(
        res,
        200,
        { ok: true, email },
        "application/json",
        { "Set-Cookie": `${SESSION_COOKIE}=${sessionId}; HttpOnly; SameSite=Lax; Path=/; Max-Age=604800` }
      );
    } catch (e) {
      return send(res, 400, { error: "Invalid request body" });
    }
  }

  // --- Static files ---
  if (req.method === "GET" && !url.pathname.startsWith("/api/")) {
    const file = path.join(PUBLIC_DIR, url.pathname === "/" ? "index.html" : url.pathname);
    if (!file.startsWith(PUBLIC_DIR) || !fs.existsSync(file)) return send(res, 404, { error: "Not found" });
    const type = file.endsWith(".js") ? "text/javascript" : "text/html";
    return send(res, 200, fs.readFileSync(file), type);
  }

  // --- Admin email login endpoint ---
  if (req.method === "POST" && url.pathname === "/auth/admin/login") {
    const ip = getClientIp(req);
    if (!checkRateLimit(`admin_login:${ip}`, 10, 10 * 60 * 1000)) {
      return send(res, 429, { error: "Too many login attempts. Please try again later." });
    }
    try {
      const body = await readBody(req);
      const email = (body.email || "").trim().toLowerCase();
      if (!isAdmin(email)) {
        return send(res, 403, { error: "Please use 'Continue with Google' to sign in securely." });
      }
      const sessionId = base64Url(randomBytes(32));
      const user = { userId: email, email, name: email, picture: null, role: "admin" };
      sessions.set(sessionId, user);
      adminLog(`Admin signed in via Continue button: ${email} (ip=${ip})`);
      return send(
        res,
        200,
        { ok: true, user },
        "application/json",
        { "Set-Cookie": `${SESSION_COOKIE}=${sessionId}; HttpOnly; SameSite=Lax; Path=/; Max-Age=604800` }
      );
    } catch {
      return send(res, 400, { error: "Invalid request body" });
    }
  }

  // --- AI Medicine Info Popup: Name, Allergy List & Company Name ---
  if (req.method === "GET" && url.pathname === "/api/medicine/info") {
    const name = (url.searchParams.get("name") || "").trim();
    if (!name) return send(res, 400, { error: "Medicine name is required" });

    const medInfoCatalog = {
      paracetamol: {
        name: "Paracetamol (Acetaminophen)",
        usage: "Used to reduce fever and relieve mild to moderate pain (headache, body ache, toothache).",
        company: "GSK (Crocin) / Micro Labs (Dolo-650) / Apex Labs (P-650)",
        allergies: ["Hypersensitivity to acetaminophen", "Severe liver disease warning", "Rare skin rash / urticaria"],
      },
      amoxicillin: {
        name: "Amoxicillin",
        usage: "Antibiotic used to treat bacterial infections (throat, ear, sinus, chest, skin, urinary).",
        company: "GSK (Mox) / Cipla (Novamox) / Sun Pharma (Almox)",
        allergies: ["Penicillin allergy", "Cephalosporin cross-allergy", "Skin rash, hives, or anaphylaxis"],
      },
      ibuprofen: {
        name: "Ibuprofen",
        usage: "Used to relieve pain, inflammation, swelling, and fever (joint pain, cramps, toothache).",
        company: "Abbott (Brufen) / Cipla (Ibugesic) / Pfizer (Advil)",
        allergies: ["NSAID / Aspirin allergy", "Asthma flare-up sensitivity", "Stomach ulcer / bleeding risk"],
      },
      metformin: {
        name: "Metformin",
        usage: "First-line oral medicine used to control high blood sugar in Type 2 diabetes.",
        company: "USV (Glycomet) / Merck (Glucophage) / Franco-Indian (Glyciphage)",
        allergies: ["Metformin hypersensitivity", "Severe kidney impairment warning", "GI upset / nausea"],
      },
      cetirizine: {
        name: "Cetirizine",
        usage: "Antihistamine used for allergy relief (sneezing, runny nose, itching, watery eyes, hives).",
        company: "Dr. Reddy's (Cetzine) / GSK (Zyrtec) / UCB (Zyrtec)",
        allergies: ["Hydroxyzine / Piperazine allergy", "Drowsiness sensitivity", "Rare itching or swelling"],
      },
      pantoprazole: {
        name: "Pantoprazole",
        usage: "Reduces stomach acid; used for acidity, heartburn, GERD, and stomach ulcers.",
        company: "Sun Pharma (Pantocid) / Alkem (Pan-40) / Aristo (Pantop)",
        allergies: ["PPI (Omeprazole/Pantoprazole) allergy", "Rare severe skin reaction", "Headache or dizziness"],
      },
      azithromycin: {
        name: "Azithromycin",
        usage: "Antibiotic used for respiratory, throat, ear, and certain skin bacterial infections.",
        company: "Pfizer (Zithromax) / Cipla (Azee) / Alembic (Azithral)",
        allergies: ["Macrolide antibiotic allergy", "Liver reaction sensitivity", "Heart rhythm (QT) warning"],
      },
      amlodipine: {
        name: "Amlodipine",
        usage: "Used to lower high blood pressure (hypertension) and prevent chest pain (angina).",
        company: "Pfizer (Norvasc) / Cipla (Amlopres) / Zydus (Amlodac)",
        allergies: ["Dihydropyridine allergy", "Ankle swelling / flushing", "Dizziness on low BP"],
      },
    };

    const key = name.toLowerCase();
    let info = null;
    for (const [k, v] of Object.entries(medInfoCatalog)) {
      if (key.includes(k) || k.includes(key)) {
        info = v;
        break;
      }
    }

    if (GEMINI_API_KEY) {
      try {
        const gRes = await fetch(
          `https://generativelanguage.googleapis.com/v1beta/models/gemini-2.5-flash:generateContent?key=${encodeURIComponent(GEMINI_API_KEY)}`,
          {
            method: "POST",
            headers: { "Content-Type": "application/json" },
            body: JSON.stringify({
              contents: [{ parts: [{ text: `Return raw JSON (no markdown) for the medicine "${name}" with exact keys: "name" (string), "usage" (1 short sentence), "company" (common manufacturers/brands string), and "allergies" (array of 3 short allergy/precaution strings).` }] }],
            }),
          }
        );
        const gData = await gRes.json();
        const rawText = gData?.candidates?.[0]?.content?.parts?.[0]?.text || "";
        const match = rawText.match(/\{[\s\S]*\}/);
        if (match) {
          const parsed = JSON.parse(match[0]);
          if (parsed.name && parsed.company && Array.isArray(parsed.allergies)) {
            return send(res, 200, { ai: true, ...parsed });
          }
        }
      } catch (e) {
        console.error("[Medicine AI Error]", e.message);
      }
    }

    if (info) return send(res, 200, { ai: false, ...info });

    // Free openFDA Drug Label API fallback (works for almost any medicine, no key needed)
    try {
      const fdaRes = await fetch(
        `https://api.fda.gov/drug/label.json?search=openfda.generic_name:"${encodeURIComponent(name)}"+OR+openfda.brand_name:"${encodeURIComponent(name)}"&limit=1`,
        { signal: AbortSignal.timeout(6000) }
      );
      if (fdaRes.ok) {
        const fdaData = await fdaRes.json();
        const item = fdaData?.results?.[0];
        if (item) {
          const openfda = item.openfda || {};
          const usageRaw = (item.indications_and_usage || item.purpose || [""])[0];
          const usage = usageRaw.replace(/\s+/g, " ").trim().slice(0, 260) || "See FDA label for usage details.";
          const brands = (openfda.brand_name || []).slice(0, 3).join(", ");
          const makers = (openfda.manufacturer_name || []).slice(0, 3).join(", ");
          const company = [makers, brands ? `(Brands: ${brands})` : ""].filter(Boolean).join(" ") || "See manufacturer label";
          const warnRaw = (item.warnings || item.do_not_use || [""])[0].replace(/\s+/g, " ").trim();
          const allergies = warnRaw
            ? [warnRaw.slice(0, 140), "Check active ingredient allergy before use", "Consult a qualified doctor or pharmacist"]
            : ["Check active ingredient allergy before use", "Stop immediately if rash or swelling occurs", "Consult a qualified doctor"];
          return send(res, 200, {
            ai: false,
            source: "openFDA",
            name: (openfda.generic_name && openfda.generic_name[0]) || name,
            usage,
            company,
            allergies,
          });
        }
      }
    } catch (e) {
      console.error("[openFDA Error]", e.message);
    }

    return send(res, 200, {
      ai: false,
      name,
      usage: "Consult your doctor or pharmacist for dosage and usage instructions.",
      company: "Check package label / pharmacy (add GEMINI_API_KEY for live lookup)",
      allergies: ["Check active ingredient allergy before use", "Stop immediately if rash or swelling occurs", "Consult a qualified doctor"],
    });
  }

  // --- PubMed Search API + AI Disease -> Related Medicines ---
  if (req.method === "GET" && url.pathname === "/api/pubmed") {
    const q = (url.searchParams.get("q") || "").trim();
    if (!q) return send(res, 400, { error: "q (search term) is required" });

    const localMedCatalog = {
      fever: [
        { name: "Paracetamol (Acetaminophen)", class: "Antipyretic / Analgesic", note: "Commonly used for fever and mild pain" },
        { name: "Ibuprofen", class: "NSAID", note: "Reduces fever and inflammation" },
      ],
      diabetes: [
        { name: "Metformin", class: "Biguanide", note: "First-line oral medicine for Type 2 diabetes" },
        { name: "Glimepiride", class: "Sulfonylurea", note: "Helps lower blood glucose levels" },
        { name: "Insulin", class: "Hormone", note: "Used for Type 1 and advanced Type 2 diabetes" },
      ],
      hypertension: [
        { name: "Amlodipine", class: "Calcium Channel Blocker", note: "Relaxes blood vessels to lower BP" },
        { name: "Losartan", class: "ARB", note: "Common blood pressure medicine" },
        { name: "Telmisartan", class: "ARB", note: "Long-acting blood pressure control" },
      ],
      migraine: [
        { name: "Sumatriptan", class: "Triptan", note: "Acute migraine relief" },
        { name: "Naproxen", class: "NSAID", note: "Reduces migraine headache pain" },
      ],
      asthma: [
        { name: "Salbutamol (Albuterol)", class: "Bronchodilator", note: "Quick-relief inhaler" },
        { name: "Budesonide", class: "Corticosteroid", note: "Controller inhaler for airway inflammation" },
      ],
      cold: [
        { name: "Cetirizine", class: "Antihistamine", note: "Helps sneezing and runny nose" },
        { name: "Paracetamol", class: "Antipyretic", note: "Relieves body ache and fever" },
      ],
      cough: [
        { name: "Dextromethorphan", class: "Antitussive", note: "Dry cough suppressant" },
        { name: "Ambroxol", class: "Mucolytic", note: "Helps loosen mucus in wet cough" },
      ],
      acidity: [
        { name: "Pantoprazole", class: "PPI", note: "Reduces stomach acid" },
        { name: "Omeprazole", class: "PPI", note: "Treats acid reflux / GERD" },
      ],
      allergy: [
        { name: "Cetirizine", class: "Antihistamine", note: "Relieves itching, rash, and sneezing" },
        { name: "Montelukast", class: "Leukotriene Inhibitor", note: "Helps allergic rhinitis & asthma" },
      ],
      infection: [
        { name: "Amoxicillin", class: "Antibiotic", note: "Prescription-only for bacterial infections" },
        { name: "Azithromycin", class: "Antibiotic", note: "Prescription-only macrolide antibiotic" },
      ],
      pain: [
        { name: "Paracetamol", class: "Analgesic", note: "Mild to moderate pain relief" },
        { name: "Ibuprofen", class: "NSAID", note: "Pain and inflammation relief" },
      ],
      thyroid: [
        { name: "Levothyroxine", class: "Thyroid Hormone", note: "Used for hypothyroidism" },
      ],
    };

    const qLower = q.toLowerCase();
    let medicines = [];
    for (const [key, list] of Object.entries(localMedCatalog)) {
      if (qLower.includes(key) || key.includes(qLower)) {
        medicines.push(...list);
      }
    }
    let usedAi = false;

    if (GEMINI_API_KEY) {
      try {
        const gRes = await fetch(
          `https://generativelanguage.googleapis.com/v1beta/models/gemini-2.5-flash:generateContent?key=${encodeURIComponent(GEMINI_API_KEY)}`,
          {
            method: "POST",
            headers: { "Content-Type": "application/json" },
            body: JSON.stringify({
              contents: [{ parts: [{ text: `For the disease/symptom "${q}", list up to 5 commonly prescribed generic medicines as a raw JSON array of objects with keys "name", "class", and "note" (very short). No markdown.` }] }],
            }),
          }
        );
        const gData = await gRes.json();
        const rawText = gData?.candidates?.[0]?.content?.parts?.[0]?.text || "";
        const match = rawText.match(/\[[\s\S]*\]/);
        if (match) {
          const parsed = JSON.parse(match[0]);
          if (Array.isArray(parsed) && parsed.length > 0) {
            medicines = parsed.slice(0, 6);
            usedAi = true;
          }
        }
      } catch (e) {
        console.error("[PubMed AI Medicines Error]", e.message);
      }
    }

    try {
      const searchRes = await fetch(
        `https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esearch.fcgi?db=pubmed&retmode=json&retmax=6&term=${encodeURIComponent(q)}`,
        { signal: AbortSignal.timeout(8000) }
      );
      const searchData = await searchRes.json();
      const ids = searchData?.esearchresult?.idlist || [];
      if (ids.length === 0) return send(res, 200, { query: q, ai: usedAi, medicines, articles: [] });

      const sumRes = await fetch(
        `https://eutils.ncbi.nlm.nih.gov/entrez/eutils/esummary.fcgi?db=pubmed&retmode=json&id=${ids.join(",")}`,
        { signal: AbortSignal.timeout(8000) }
      );
      const sumData = await sumRes.json();
      const result = sumData?.result || {};
      const articles = ids
        .map((id) => {
          const item = result[id];
          if (!item) return null;
          return {
            pmid: id,
            title: item.title || "Untitled",
            authors: (item.authors || []).slice(0, 3).map((a) => a.name).join(", "),
            journal: item.source || "",
            pubdate: item.pubdate || "",
            url: `https://pubmed.ncbi.nlm.nih.gov/${id}/`,
          };
        })
        .filter(Boolean);
      return send(res, 200, { query: q, ai: usedAi, medicines, articles });
    } catch (e) {
      console.error("[PubMed Error]", e.message);
      return send(res, 200, { query: q, ai: usedAi, medicines, articles: [] });
    }
  }

  // --- AI Latest: Hospitals by city with specializations ---
  if (req.method === "GET" && url.pathname === "/api/ai/latest") {
    const city = (url.searchParams.get("city") || "Vizag").trim();
    const hospitalCatalog = {
      vizag: [
        { name: "Apollo Hospitals, Health City", specialization: "Cardiology & Multi-Specialty", doctor: "Dr. Ravi Kumar", location: "Arilova, Vizag" },
        { name: "CARE Hospitals", specialization: "Neurology & Cardiac Care", doctor: "Dr. Lakshmi Narayana", location: "Ramnagar, Vizag" },
        { name: "KIMS ICON Hospital", specialization: "Orthopedics & Oncology", doctor: "Dr. Srinivas Rao", location: "Sheela Nagar, Vizag" },
        { name: "SevenHills Hospital", specialization: "General Medicine & Pediatrics", doctor: "Dr. Padma Priya", location: "Rockdale Layout, Vizag" },
        { name: "Medicover Hospitals", specialization: "Gastroenterology & Nephrology", doctor: "Dr. Mahesh Babu", location: "MVP Colony, Vizag" },
        { name: "Queen's NRI Hospital", specialization: "ENT, Dermatology & Surgery", doctor: "Dr. Anitha Reddy", location: "Seethammadhara, Vizag" },
      ],
      hyderabad: [
        { name: "Apollo Hospitals, Jubilee Hills", specialization: "Cardiology & Oncology", doctor: "Dr. Pratap Reddy", location: "Jubilee Hills, Hyderabad" },
        { name: "Yashoda Hospitals", specialization: "Neurology & Pulmonology", doctor: "Dr. Suresh Rao", location: "Somajiguda, Hyderabad" },
        { name: "KIMS Hospitals", specialization: "Orthopedics & Transplants", doctor: "Dr. Bhaskar Rao", location: "Secunderabad, Hyderabad" },
      ],
      vijayawada: [
        { name: "Manipal Hospital", specialization: "Cardiology & Multi-Specialty", doctor: "Dr. Kiran Kumar", location: "Tadepalli, Vijayawada" },
        { name: "Ramesh Hospitals", specialization: "Cardiac & Critical Care", doctor: "Dr. Ramesh Babu", location: "Gurunanak Colony, Vijayawada" },
      ],
    };
    const key = city.toLowerCase().includes("visakha") ? "vizag" : city.toLowerCase();
    const fallbackItems = hospitalCatalog[key] || hospitalCatalog.vizag;

    return send(res, 200, {
      ai: false,
      city,
      items: fallbackItems,
    });
  }

  // --- Current user endpoint ---
  if (req.method === "GET" && url.pathname === "/api/me") {
    const session = getSession(req);
    if (!session) return send(res, 401, { error: "Not signed in" });
    recordUserSync(session.userId, req, { name: session.name });
    return send(res, 200, { ...session, role: isAdmin(session.email) ? "admin" : "user" });
  }

  // --- User sync (last seen + optional location) ---
  if (req.method === "POST" && url.pathname === "/api/sync") {
    const session = getSession(req);
    if (!session) return send(res, 401, { error: "Not signed in" });
    try {
      const body = await readBody(req);
      const location = body.location ? String(body.location).slice(0, 120) : null;
      recordUserSync(session.userId, req, { location, name: session.name });
      return send(res, 200, { ok: true, lastSync: userRegistry.get(session.userId).lastSync });
    } catch {
      return send(res, 400, { error: "Invalid request body" });
    }
  }

  // --- User messages inbox ---
  if (req.method === "GET" && url.pathname === "/api/messages") {
    const session = getSession(req);
    if (!session) return send(res, 401, { error: "Not signed in" });
    return send(res, 200, userMessages.get(session.userId) || []);
  }

  // --- Admin-only API: list all users + last sync + location + send message ---
  if (req.method === "GET" && url.pathname === "/api/admin/users") {
    const session = getSession(req);
    if (!session || !isAdmin(session.userId)) return send(res, 403, { error: "Admin access required" });

    let taskCounts = {};
    if (firestore) {
      try {
        const snap = await firestore.collection("tasks").get();
        snap.docs.forEach((doc) => {
          const uid = doc.data().userId || "unknown";
          taskCounts[uid] = (taskCounts[uid] || 0) + 1;
          if (!userRegistry.has(uid)) {
            userRegistry.set(uid, { userId: uid, email: uid, name: uid, role: isAdmin(uid) ? "admin" : "user", lastSync: null, location: null, ip: null });
          }
        });
      } catch {}
    } else {
      readTasks().forEach((t) => {
        const uid = t.userId || "unknown";
        taskCounts[uid] = (taskCounts[uid] || 0) + 1;
        if (!userRegistry.has(uid)) {
          userRegistry.set(uid, { userId: uid, email: uid, name: uid, role: isAdmin(uid) ? "admin" : "user", lastSync: null, location: null, ip: null });
        }
      });
    }

    const users = Array.from(userRegistry.values()).map((u) => ({
      ...u,
      taskCount: taskCounts[u.userId] || 0,
      messageCount: (userMessages.get(u.userId) || []).length,
    }));
    return send(res, 200, users);
  }

  if (req.method === "POST" && url.pathname === "/api/admin/message") {
    const session = getSession(req);
    if (!session || !isAdmin(session.userId)) return send(res, 403, { error: "Admin access required" });
    try {
      const body = await readBody(req);
      const to = String(body.to || "").trim();
      const text = String(body.text || "").trim();
      if (!to || !text) return send(res, 400, { error: "to and text are required" });
      const msg = { id: randomUUID(), from: "admin", text, sentAt: new Date().toISOString() };
      const list = userMessages.get(to) || [];
      list.unshift(msg);
      userMessages.set(to, list);
      adminLog(`Sent message to ${to}: "${text}"`);
      return send(res, 201, msg);
    } catch {
      return send(res, 400, { error: "Invalid request body" });
    }
  }

  const adminDelMatch = url.pathname.match(/^\/api\/admin\/users\/([^/]+)$/);
  if (adminDelMatch && req.method === "DELETE") {
    const session = getSession(req);
    if (!session || !isAdmin(session.userId)) return send(res, 403, { error: "Admin access required" });
    const target = decodeURIComponent(adminDelMatch[1]);
    if (isAdmin(target)) return send(res, 400, { error: "Cannot delete admin user" });

    userRegistry.delete(target);
    userMessages.delete(target);
    for (const [sid, s] of sessions) {
      if (s.userId === target || s.email === target) sessions.delete(sid);
    }

    let deletedTasks = 0;
    if (firestore) {
      try {
        const snap = await firestore.collection("tasks").where("userId", "==", target).get();
        const batch = firestore.batch();
        snap.docs.forEach((doc) => {
          batch.delete(doc.ref);
          deletedTasks += 1;
        });
        if (deletedTasks > 0) await batch.commit();
      } catch (e) {
        console.error("[Admin Delete Firestore Error]", e.message);
      }
    } else {
      const tasks = readTasks();
      const kept = tasks.filter((t) => t.userId !== target);
      deletedTasks = tasks.length - kept.length;
      if (deletedTasks > 0) writeTasks(kept);
    }

    adminLog(`Deleted user ${target} (${deletedTasks} task(s) removed).`);
    return send(res, 200, { ok: true, deletedTasks });
  }

  // --- SSO token endpoints (shared auth for Jewellery ERP & Event ERP) ---
  if (req.method === "GET" && url.pathname === "/auth/sso/token") {
    const session = getSession(req);
    if (!session) return send(res, 401, { error: "Not signed in" });
    return send(res, 200, { token: signSsoToken(session), expiresIn: 300 });
  }

  if (req.method === "GET" && url.pathname === "/auth/sso/verify") {
    const token = url.searchParams.get("token");
    const payload = verifySsoToken(token);
    if (!payload) return send(res, 401, { valid: false, error: "Invalid or expired SSO token" });
    return send(res, 200, { valid: true, user: payload });
  }

  if (req.method === "POST" && url.pathname === "/auth/sso/login") {
    try {
      const body = await readBody(req);
      const payload = verifySsoToken(body.token);
      if (!payload || !payload.email) {
        return send(res, 401, { error: "Invalid or expired SSO token" });
      }
      const sessionId = base64Url(randomBytes(32));
      const user = {
        userId: payload.sub || payload.email,
        email: payload.email,
        name: payload.name || payload.email,
        picture: null,
      };
      sessions.set(sessionId, user);
      return send(
        res,
        200,
        { ok: true, user },
        "application/json",
        { "Set-Cookie": `${SESSION_COOKIE}=${sessionId}; HttpOnly; SameSite=Lax; Path=/; Max-Age=604800` }
      );
    } catch {
      return send(res, 400, { error: "Invalid request body" });
    }
  }

  // --- Site Links API ---
  if (url.pathname.startsWith("/api/links")) {
    const ip = getClientIp(req);
    if (!checkRateLimit(`api:${ip}`, 60, 60 * 1000)) {
      return send(res, 429, { error: "Too many requests. Please slow down." });
    }
    const session = getSession(req);
    if (!session) return send(res, 401, { error: "Not signed in" });
    const userId = session.userId;

    let links = readLinks();
    let mine = links.filter((l) => l.userId === userId);
    if (mine.length === 0 && req.method === "GET" && url.pathname === "/api/links") {
      mine = defaultLinksForUser(userId);
      links.push(...mine);
      writeLinks(links);
    }

    if (req.method === "POST" && url.pathname === "/api/links/suggest") {
      try {
        const body = await readBody(req);
        const query = (body.query || "").trim();
        if (!query) return send(res, 400, { error: "query is required" });

        // Local catalog of known apps & common sites (instant fallback)
        const catalog = [
          ...mine.map((l) => ({ label: l.label, url: l.url })),
          { label: "Jewellery ERP", url: "https://jewellery-erp-phi.vercel.app/" },
          { label: "Event ERP", url: "https://erp-event-ydwt-me0dj0dxk-santoshkarthikm-9487s-projects.vercel.app" },
          { label: "Vercel Dashboard", url: "https://vercel.com/santoshkarthikm-9487s-projects" },
          { label: "GitHub", url: "https://github.com" },
          { label: "Google Drive", url: "https://drive.google.com" },
          { label: "Gmail", url: "https://mail.google.com" },
          { label: "YouTube", url: "https://youtube.com" },
        ];
        const q = query.toLowerCase();
        const localMatches = catalog.filter(
          (item, idx, arr) =>
            arr.findIndex((x) => x.url === item.url) === idx &&
            (item.label.toLowerCase().includes(q) || item.url.toLowerCase().includes(q) || q.includes(item.label.toLowerCase()))
        );

        // If GEMINI_API_KEY is set, ask Gemini to interpret the voice/text command
        if (GEMINI_API_KEY) {
          try {
            const gRes = await fetch(
              `https://generativelanguage.googleapis.com/v1beta/models/gemini-2.5-flash:generateContent?key=${encodeURIComponent(GEMINI_API_KEY)}`,
              {
                method: "POST",
                headers: { "Content-Type": "application/json" },
                body: JSON.stringify({
                  contents: [
                    {
                      parts: [
                        {
                          text: `Convert this user voice/text request into a JSON object with keys "label" and "url" (must start with https:// or /). Only return raw JSON, no markdown. Request: "${query}". Known apps: ${JSON.stringify(catalog.slice(0, 8))}`,
                        },
                      ],
                    },
                  ],
                }),
              }
            );
            const gData = await gRes.json();
            const rawText = gData?.candidates?.[0]?.content?.parts?.[0]?.text || "";
            const jsonMatch = rawText.match(/\{[\s\S]*\}/);
            if (jsonMatch) {
              const parsed = JSON.parse(jsonMatch[0]);
              if (parsed.label && parsed.url) {
                return send(res, 200, { ai: true, label: parsed.label, url: parsed.url, suggestions: localMatches.slice(0, 5) });
              }
            }
          } catch (err) {
            console.error("[AI Suggest Error]", err.message);
          }
        }

        // Smart local fallback
        if (localMatches.length > 0) {
          return send(res, 200, { ai: false, label: localMatches[0].label, url: localMatches[0].url, suggestions: localMatches.slice(0, 5) });
        }
        const cleaned = query.replace(/^open\s+|^add\s+|^go to\s+/i, "").trim();
        const guessedUrl = /^https?:\/\/|^\//i.test(cleaned)
          ? cleaned
          : `https://${cleaned.toLowerCase().replace(/\s+/g, "")}.com`;
        return send(res, 200, {
          ai: false,
          label: cleaned.charAt(0).toUpperCase() + cleaned.slice(1),
          url: guessedUrl,
          suggestions: catalog.slice(0, 4),
        });
      } catch {
        return send(res, 400, { error: "Invalid request body" });
      }
    }

    if (req.method === "GET" && url.pathname === "/api/links/health") {
      const results = await Promise.all(
        mine.map(async (l) => {
          if (!/^https?:\/\//i.test(l.url)) {
            return { id: l.id, ok: true, status: 200, latencyMs: 0 };
          }
          const start = Date.now();
          try {
            let r = await fetch(l.url, { method: "HEAD", signal: AbortSignal.timeout(5000) });
            if (r.status === 405) {
              r = await fetch(l.url, { method: "GET", signal: AbortSignal.timeout(5000) });
            }
            return { id: l.id, ok: r.status >= 200 && r.status < 400, status: r.status, latencyMs: Date.now() - start };
          } catch (err) {
            return { id: l.id, ok: false, status: 0, latencyMs: Date.now() - start, error: err.name || "Error" };
          }
        })
      );
      return send(res, 200, results);
    }

    try {
      if (req.method === "GET" && url.pathname === "/api/links") {
        return send(res, 200, mine);
      }
      if (req.method === "POST" && url.pathname === "/api/links") {
        const body = await readBody(req);
        const label = (body.label || "").trim();
        const linkUrl = (body.url || "").trim();
        const category = (body.category || "Site").trim();
        if (!label || !linkUrl) return send(res, 400, { error: "label and url are required" });
        if (!/^(\/|https?:\/\/)/i.test(linkUrl)) {
          return send(res, 400, { error: "url must start with /, http://, or https://" });
        }
        const link = { id: randomUUID(), userId, label, url: linkUrl, category };
        links.push(link);
        writeLinks(links);
        return send(res, 201, link);
      }
      const lmatch = url.pathname.match(/^\/api\/links\/([^/]+)$/);
      if (lmatch && req.method === "DELETE") {
        const idx = links.findIndex((l) => l.id === lmatch[1] && l.userId === userId);
        if (idx === -1) return send(res, 404, { error: "Link not found" });
        links.splice(idx, 1);
        writeLinks(links);
        return send(res, 204, "", "text/plain");
      }
      return send(res, 405, { error: "Method not allowed" });
    } catch (e) {
      return send(res, 400, { error: "Invalid request body" });
    }
  }

  // --- Meta WhatsApp Cloud API endpoint ---
  if (req.method === "POST" && url.pathname === "/api/whatsapp/send") {
    const ip = getClientIp(req);
    if (!checkRateLimit(`wa:${ip}`, 10, 60 * 1000)) {
      return send(res, 429, { error: "Too many WhatsApp requests. Please slow down." });
    }
    const session = getSession(req);
    if (!session) return send(res, 401, { error: "Not signed in" });
    if (!WHATSAPP_TOKEN || !WHATSAPP_PHONE_NUMBER_ID) {
      return send(res, 500, { error: "Missing WHATSAPP_TOKEN or WHATSAPP_PHONE_NUMBER_ID in .env" });
    }
    try {
      const body = await readBody(req);
      const to = String(body.to || "").replace(/[^\d]/g, "");
      const message = String(body.message || "").trim();
      if (!to || to.length < 10) return send(res, 400, { error: "Enter phone number with country code (e.g. 919876543210)" });
      if (!message) return send(res, 400, { error: "Message is required" });

      const waRes = await fetch(`https://graph.facebook.com/v21.0/${WHATSAPP_PHONE_NUMBER_ID}/messages`, {
        method: "POST",
        headers: {
          Authorization: `Bearer ${WHATSAPP_TOKEN}`,
          "Content-Type": "application/json",
        },
        body: JSON.stringify({
          messaging_product: "whatsapp",
          to,
          type: "text",
          text: { body: message },
        }),
      });
      const data = await waRes.json();
      if (!waRes.ok) {
        console.error("[WhatsApp Error]", waRes.status, data);
        return send(res, 502, { error: data?.error?.message || "Failed to send WhatsApp message" });
      }
      return send(res, 200, { ok: true, id: data?.messages?.[0]?.id || null });
    } catch (e) {
      return send(res, 400, { error: "Invalid request body" });
    }
  }

  if (!url.pathname.startsWith("/api/tasks")) return send(res, 404, { error: "Not found" });

  const ip = getClientIp(req);
  if (!checkRateLimit(`api:${ip}`, 60, 60 * 1000)) {
    return send(res, 429, { error: "Too many requests. Please slow down." });
  }

  const session = getSession(req);
  if (!session) return send(res, 401, { error: "Not signed in" });
  const userId = session.userId;

  if (firestore) {
    try {
      const col = firestore.collection("tasks");
      if (req.method === "GET" && url.pathname === "/api/tasks") {
        await cleanupOverdueTasks();
        const snap = await col.where("userId", "==", userId).get();
        const mine = snap.docs.map((doc) => ({ id: doc.id, ...doc.data() }));
        return send(res, 200, mine);
      }
      if (req.method === "POST" && url.pathname === "/api/tasks") {
        const body = await readBody(req);
        if (!body.title || !body.title.trim()) return send(res, 400, { error: "title is required" });
        const id = randomUUID();
        const task = { id, userId, title: body.title.trim(), done: false, dueDate: body.dueDate || null };
        await col.doc(id).set(task);
        return send(res, 201, task);
      }
      const match = url.pathname.match(/^\/api\/tasks\/([^/]+)$/);
      if (match && req.method === "PATCH") {
        const ref = col.doc(match[1]);
        const doc = await ref.get();
        if (!doc.exists || doc.data().userId !== userId) return send(res, 404, { error: "Task not found" });
        const body = await readBody(req);
        const updates = {};
        if (typeof body.done === "boolean") updates.done = body.done;
        if (typeof body.title === "string" && body.title.trim()) updates.title = body.title.trim();
        if ("dueDate" in body) updates.dueDate = body.dueDate || null;
        await ref.update(updates);
        return send(res, 200, { id: doc.id, ...doc.data(), ...updates });
      }
      if (match && req.method === "DELETE") {
        const ref = col.doc(match[1]);
        const doc = await ref.get();
        if (!doc.exists || doc.data().userId !== userId) return send(res, 404, { error: "Task not found" });
        await ref.delete();
        return send(res, 204, "", "text/plain");
      }
      return send(res, 405, { error: "Method not allowed" });
    } catch (e) {
      console.error("[Firestore Error]", e.message);
      return send(res, 500, { error: "Database error" });
    }
  }

  const tasks = readTasks();
  const mine = tasks.filter((t) => t.userId === userId);

  try {
    if (req.method === "GET" && url.pathname === "/api/tasks") {
      await cleanupOverdueTasks();
      const refreshed = readTasks().filter((t) => t.userId === userId);
      return send(res, 200, refreshed);
    }
    if (req.method === "POST" && url.pathname === "/api/tasks") {
      const body = await readBody(req);
      if (!body.title || !body.title.trim()) return send(res, 400, { error: "title is required" });
      const task = { id: randomUUID(), userId, title: body.title.trim(), done: false, dueDate: body.dueDate || null };
      tasks.push(task);
      writeTasks(tasks);
      return send(res, 201, task);
    }
    const match = url.pathname.match(/^\/api\/tasks\/([^/]+)$/);
    if (match && req.method === "PATCH") {
      const task = tasks.find((t) => t.id === match[1] && t.userId === userId);
      if (!task) return send(res, 404, { error: "Task not found" });
      const body = await readBody(req);
      if (typeof body.done === "boolean") task.done = body.done;
      if (typeof body.title === "string" && body.title.trim()) task.title = body.title.trim();
      if ("dueDate" in body) task.dueDate = body.dueDate || null;
      writeTasks(tasks);
      return send(res, 200, task);
    }
    if (match && req.method === "DELETE") {
      const idx = tasks.findIndex((t) => t.id === match[1] && t.userId === userId);
      if (idx === -1) return send(res, 404, { error: "Task not found" });
      tasks.splice(idx, 1);
      writeTasks(tasks);
      return send(res, 204, "", "text/plain");
    }
    return send(res, 405, { error: "Method not allowed" });
  } catch (e) {
    return send(res, 400, { error: "Invalid request body" });
  }
});

server.listen(PORT, () => {
  console.log(`Task app running at http://localhost:${PORT}`);
  adminLog(`Admin role enabled for: ${ADMIN_USERS.join(", ")}`);
  adminLog("Type 'help' in this terminal for admin-only commands.");
  cleanupOverdueTasks();
  setInterval(cleanupOverdueTasks, 60 * 60 * 1000);
});

// Admin-only interactive terminal control (output stays in terminal only)
if (process.stdin && process.stdin.isTTY) {
  const readline = require("readline");
  const rl = readline.createInterface({ input: process.stdin, output: process.stdout });
  rl.on("line", async (input) => {
    const line = input.trim();
    const [cmd, ...args] = line.split(/\s+/);
    if (!cmd) return;

    if (cmd === "help") {
      console.log("[ADMIN COMMANDS]");
      console.log("  help          - Show this help menu");
      console.log("  roles         - Show configured admin emails");
      console.log("  users         - List active signed-in sessions");
      console.log("  tasks         - Show all tasks");
      console.log("  kick <email>  - Sign out a user immediately");
      console.log("  clear         - Clear the terminal");
    } else if (cmd === "roles") {
      adminLog(`Admins: ${ADMIN_USERS.join(", ")}`);
    } else if (cmd === "users") {
      if (sessions.size === 0) {
        adminLog("No active sessions.");
      } else {
        for (const [, s] of sessions) {
          adminLog(`${s.email} [${isAdmin(s.email) ? "admin" : "user"}]`);
        }
      }
    } else if (cmd === "tasks") {
      if (firestore) {
        try {
          const snap = await firestore.collection("tasks").get();
          adminLog(`Total Firestore tasks: ${snap.size}`);
          snap.docs.forEach((doc) => {
            const t = doc.data();
            console.log(`  - [${t.done ? "x" : " "}] ${t.title} (${t.userId}${t.dueDate ? `, due ${t.dueDate}` : ""})`);
          });
        } catch (e) {
          adminLog(`Firestore read error: ${e.message}`);
        }
      } else {
        const all = readTasks();
        adminLog(`Total local tasks: ${all.length}`);
        all.forEach((t) => {
          console.log(`  - [${t.done ? "x" : " "}] ${t.title} (${t.userId}${t.dueDate ? `, due ${t.dueDate}` : ""})`);
        });
      }
    } else if (cmd === "kick") {
      const target = (args[0] || "").trim().toLowerCase();
      if (!target) return adminLog("Usage: kick <email>");
      let removed = 0;
      for (const [sid, s] of sessions) {
        if ((s.email || "").toLowerCase() === target) {
          sessions.delete(sid);
          removed += 1;
        }
      }
      adminLog(`Kicked ${target} (${removed} session(s) removed).`);
    } else if (cmd === "clear") {
      console.clear();
    } else {
      adminLog(`Unknown command: ${cmd}. Type 'help' for options.`);
    }
  });
}
