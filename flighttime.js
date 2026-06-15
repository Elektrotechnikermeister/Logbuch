/* =============================================================================
 * flighttime.js
 * -----------------------------------------------------------------------------
 * Umgebungs-agnostische Bibliothek zur Berechnung von Tag-/Nacht-Flugzeiten
 * entlang einer Grosskreis-Route (Slerp) mit NOAA-Sonnenstandsalgorithmus.
 *
 * - Reine Berechnung: keine I/O, kein DOM, keine externen Libraries.
 * - Zeit ausschliesslich als UTC-Epoch-Millisekunden (Number). Kein Date-Parsing,
 *   keine lokalen Zeitzonen -> Mitternacht / 180-Grad-Datumsgrenze / beliebige
 *   Zeitzonen sind automatisch korrekt (nur Epoch-Differenzen, keine Kalenderfelder).
 * - Winkel intern in Radiant, oeffentliche API in Grad.
 * - Determinismus: gleiche Eingaben -> bitgleiche Ausgaben.
 *
 * UMD: setzt window.FlightTime im Browser UND module.exports in Node (CommonJS).
 * ===========================================================================*/

(function (root, factory) {
  if (typeof module === 'object' && module.exports) {
    // Node / CommonJS
    module.exports = factory();
  } else if (typeof define === 'function' && define.amd) {
    // AMD (optional)
    define([], factory);
  } else {
    // Browser-Global
    root.FlightTime = factory();
  }
}(typeof self !== 'undefined' ? self : this, function () {
  'use strict';

  // ===========================================================================
  // 2. Konstanten & Hilfsfunktionen
  // ===========================================================================
  var DEG = Math.PI / 180;   // Grad   -> Radiant
  var RAD = 180 / Math.PI;   // Radiant -> Grad

  var THRESHOLD_CIVIL  = -6.0;     // Grad: Nacht wenn Hoehe < -6 Grad (buergerliche Daemmerung)
  var THRESHOLD_SUNSET = -0.833;   // Grad: Nacht wenn Hoehe < -0.833 Grad (= -50', Sonnenunter-/aufgang)

  var MS_PER_DAY    = 86400000;
  var MS_PER_MINUTE = 60000;

  var EPS_ANGLE = 1e-8;            // rad: Schwelle fuer Slerp-Sonderfaelle

  function clamp(x, lo, hi) {
    return Math.min(hi, Math.max(lo, x));
  }

  // ===========================================================================
  // 3. Nacht-Definition (umschaltbar)
  // ===========================================================================
  function thresholdForNightDef(nightDef) {
    if (nightDef === 'civil')  { return THRESHOLD_CIVIL;  }   // -6.0
    if (nightDef === 'sunset') { return THRESHOLD_SUNSET; }   // -0.833
    throw new Error("unknown nightDef: " + nightDef);
  }

  // ===========================================================================
  // 4. Grosskreis-Interpolation (Slerp)
  // ===========================================================================

  // 4.1 Lat/Lon (Grad) -> kartesischer Einheitsvektor
  function latLonToVec(lat, lon) {
    var phi    = lat * DEG;
    var lambda = lon * DEG;
    var cphi   = Math.cos(phi);
    return {
      x: cphi * Math.cos(lambda),
      y: cphi * Math.sin(lambda),
      z: Math.sin(phi)
    };
  }

  // 4.2 Einheitsvektor -> Lat/Lon (Grad)
  function vecToLatLon(v) {
    var lat = Math.atan2(v.z, Math.sqrt(v.x * v.x + v.y * v.y)) * RAD;
    var lon = Math.atan2(v.y, v.x) * RAD;   // atan2 liefert lon in (-180, 180] korrekt
    return [lat, lon];
  }

  function dot(a, b) {
    return a.x * b.x + a.y * b.y + a.z * b.z;
  }

  function norm(v) {
    return Math.sqrt(v.x * v.x + v.y * v.y + v.z * v.z);
  }

  function scale(v, s) {
    return { x: v.x * s, y: v.y * s, z: v.z * s };
  }

  function add(a, b) {
    return { x: a.x + b.x, y: a.y + b.y, z: a.z + b.z };
  }

  function normalize(v) {
    var n = norm(v);
    // n > 0 garantiert in allen Aufruf-Pfaden (Einheitsvektoren / Mischungen davon)
    return scale(v, 1 / n);
  }

  // Konstruktion eines stabilen Orthonormalvektors T senkrecht zu A (Gram-Schmidt).
  // Waehle die betragskleinste Achse, um Parallelitaet zu vermeiden.
  function orthonormalTo(A) {
    var ax = Math.abs(A.x), ay = Math.abs(A.y), az = Math.abs(A.z);
    var e;
    if (ax <= ay && ax <= az) {
      e = { x: 1, y: 0, z: 0 };
    } else if (ay <= az) {
      e = { x: 0, y: 1, z: 0 };
    } else {
      e = { x: 0, y: 0, z: 1 };
    }
    var d = dot(e, A);
    var T = { x: e.x - d * A.x, y: e.y - d * A.y, z: e.z - d * A.z };
    return normalize(T);
  }

  // 4.3 Slerp (Spherical Linear Interpolation).
  // Optionales 4. Argument "warnings": Array, in das Hinweise (Antipoden) gesammelt werden.
  function slerp(A, B, f, warnings) {
    var d  = clamp(dot(A, B), -1, 1);
    var om = Math.acos(d);   // Zentralwinkel in [0, pi]

    // Sonderfall 1 - nahezu identische Punkte: LERP + Normalisierung (stabil).
    if (om < EPS_ANGLE) {
      var p1 = add(scale(A, 1 - f), scale(B, f));
      return normalize(p1);
    }

    // Sonderfall 2 - Antipoden: Grosskreis nicht eindeutig. Deterministische Ersatzbahn.
    if (om > Math.PI - EPS_ANGLE) {
      if (warnings && warnings.indexOf('antipodal: great-circle route is ambiguous') === -1) {
        warnings.push('antipodal: great-circle route is ambiguous');
      }
      var T     = orthonormalTo(A);
      var theta = f * Math.PI;
      return add(scale(A, Math.cos(theta)), scale(T, Math.sin(theta)));
    }

    // Standardfall.
    var sOm = Math.sin(om);
    var a   = Math.sin((1 - f) * om) / sOm;
    var b   = Math.sin(f * om) / sOm;
    var P   = add(scale(A, a), scale(B, b));
    return normalize(P);   // P ist bereits nahezu Einheitsvektor; harmlos
  }

  // 4.4 Oeffentliche Slerp-Funktion.
  function interpolateGreatCircle(lat1, lon1, lat2, lon2, f, warnings) {
    var A = latLonToVec(lat1, lon1);
    var B = latLonToVec(lat2, lon2);
    var P = slerp(A, B, f, warnings);
    return vecToLatLon(P);   // [latDeg, lonDeg]
  }

  // ===========================================================================
  // 5. Sonnenhoehe - NOAA Solar Position Algorithm (ohne Refraktionskorrektur)
  // ===========================================================================

  // 5.1 Julianisches Datum (UT) aus Epoch-ms.
  function julianDate(dateMs) {
    return dateMs / MS_PER_DAY + 2440587.5;   // 2440587.5 = JD von 1970-01-01T00:00Z
  }

  // Julianisches Jahrhundert seit J2000.0
  function julianCentury(dateMs) {
    return (julianDate(dateMs) - 2451545.0) / 36525.0;
  }

  // 5.10 Equation of Time (Minuten). Benoetigt T.
  function equationOfTimeMin(T) {
    // 5.2 Geometrische mittlere Laenge der Sonne (Grad, mod 360)
    var L0 = 280.46646 + T * (36000.76983 + T * 0.0003032);
    L0 = ((L0 % 360) + 360) % 360;

    // 5.3 Geometrische mittlere Anomalie der Sonne (Grad)
    var M = 357.52911 + T * (35999.05029 - T * 0.0001537);

    // 5.4 Exzentrizitaet der Erdbahn
    var e = 0.016708634 - T * (0.000042037 + T * 0.0000001267);

    // 5.8 mittlere Schiefe der Ekliptik (Grad) + Korrektur (5.7/5.8)
    var eps0 = 23 + (26 + (21.448 - T * (46.8150 + T * (0.00059 - T * 0.001813))) / 60) / 60;
    var Om   = 125.04 - 1934.136 * T;
    var epsCorr = eps0 + 0.00256 * Math.cos(Om * DEG);

    var epsr = epsCorr * DEG;
    var y    = Math.tan(epsr / 2);
    y = y * y;   // tan^2(eps/2)

    var L0r = L0 * DEG;
    var Mr  = M * DEG;

    var EoT_rad =
        y * Math.sin(2 * L0r)
      - 2 * e * Math.sin(Mr)
      + 4 * e * y * Math.sin(Mr) * Math.cos(2 * L0r)
      - 0.5 * y * y * Math.sin(4 * L0r)
      - 1.25 * e * e * Math.sin(2 * Mr);

    return 4 * (EoT_rad * RAD);   // Bogengrad -> Zeitminuten (4 min / Grad)
  }

  // 5.9 Deklination der Sonne (Grad). Benoetigt T.
  function solarDeclinationDeg(T) {
    // 5.2 mittlere Laenge
    var L0 = 280.46646 + T * (36000.76983 + T * 0.0003032);
    L0 = ((L0 % 360) + 360) % 360;

    // 5.3 mittlere Anomalie
    var M = 357.52911 + T * (35999.05029 - T * 0.0001537);
    var Mr = M * DEG;

    // 5.5 Mittelpunktsgleichung (equation of center)
    var C =
        (1.914602 - T * (0.004817 + T * 0.000014)) * Math.sin(Mr)
      + (0.019993 - T * 0.000101) * Math.sin(2 * Mr)
      + 0.000289 * Math.sin(3 * Mr);

    // 5.6 wahre Laenge
    var trueLong = L0 + C;

    // 5.7 scheinbare Laenge (Nutation/Aberration)
    var Om   = 125.04 - 1934.136 * T;
    var lApp = trueLong - 0.00569 - 0.00478 * Math.sin(Om * DEG);

    // 5.8 korrigierte Schiefe der Ekliptik
    var eps0 = 23 + (26 + (21.448 - T * (46.8150 + T * (0.00059 - T * 0.001813))) / 60) / 60;
    var epsCorr = eps0 + 0.00256 * Math.cos(Om * DEG);

    // 5.9 Deklination
    var sinDelta = Math.sin(epsCorr * DEG) * Math.sin(lApp * DEG);
    return Math.asin(clamp(sinDelta, -1, 1)) * RAD;
  }

  // 5.13 Oeffentliche Funktion: Sonnenhoehe in Grad (ohne Refraktion).
  function solarElevationDeg(lat, lon, dateMs) {
    var T = julianCentury(dateMs);

    var delta = solarDeclinationDeg(T);   // Grad
    var EoT   = equationOfTimeMin(T);     // Minuten

    // 5.11 wahre Sonnenzeit & Stundenwinkel (reine ms-Arithmetik, kein Date)
    var msIntoUTCDay = ((dateMs % MS_PER_DAY) + MS_PER_DAY) % MS_PER_DAY;
    var minutesUTC   = msIntoUTCDay / MS_PER_MINUTE;     // 0 .. 1440 (float)

    var TST = minutesUTC + EoT + 4 * lon;               // 4 min / Grad, Ost positiv
    TST = ((TST % 1440) + 1440) % 1440;

    var H = TST / 4 - 180;                              // Stundenwinkel in Grad, (-180, 180]

    // 5.12 Hoehenwinkel
    var phi = lat * DEG;
    var dr  = delta * DEG;
    var Hr  = H * DEG;

    var sinElev = Math.sin(phi) * Math.sin(dr)
                + Math.cos(phi) * Math.cos(dr) * Math.cos(Hr);

    return Math.asin(clamp(sinElev, -1, 1)) * RAD;
  }

  // ===========================================================================
  // 6. Hauptberechnung computeFlight
  // ===========================================================================
  function computeFlight(opts) {
    opts = opts || {};
    var lat1 = opts.lat1, lon1 = opts.lon1;
    var lat2 = opts.lat2, lon2 = opts.lon2;
    var depMs = opts.depMs, arrMs = opts.arrMs;
    var nightDef = (opts.nightDef === undefined) ? 'civil' : opts.nightDef;
    var stepSec  = (opts.stepSec  === undefined) ? 60      : opts.stepSec;

    // 6.2 Validierung -------------------------------------------------------
    function validCoord(lat, lon) {
      return typeof lat === 'number' && typeof lon === 'number'
          && isFinite(lat) && isFinite(lon)
          && lat >= -90 && lat <= 90 && lon >= -180 && lon <= 180;
    }
    if (!validCoord(lat1, lon1) || !validCoord(lat2, lon2)) {
      throw new RangeError("lat must be in [-90,90] and lon in [-180,180]");
    }
    if (typeof depMs !== 'number' || typeof arrMs !== 'number'
        || !isFinite(depMs) || !isFinite(arrMs)) {
      throw new TypeError("depMs and arrMs must be finite numbers");
    }
    if (nightDef !== 'civil' && nightDef !== 'sunset') {
      throw new Error("unknown nightDef: " + nightDef);
    }
    if (typeof stepSec !== 'number' || !isFinite(stepSec) || stepSec <= 0) {
      throw new RangeError("stepSec must be > 0");
    }
    if (arrMs <= depMs) {
      throw new RangeError("arrMs must be greater than depMs (arrival before/equal departure)");
    }

    // 6.3 Mittelpunkt-Klassifikation (numerische Integration) ---------------
    var durationMs = arrMs - depMs;
    var stepMs     = stepSec * 1000;
    // Schutz vor Einfrieren: absurde Dauer / winziges stepSec -> Schrittzahl begrenzen.
    if (durationMs / stepMs > 200000) {
      throw new RangeError("too many integration steps (reduce duration or increase stepSec)");
    }
    var threshold  = thresholdForNightDef(nightDef);

    var dayMs    = 0;
    var nightMs  = 0;
    var steps    = 0;
    var warnings = [];

    // Endpunkt-Vektoren + Slerp-Parameter EINMAL vorbereiten (Route ist fix; nur f aendert sich).
    var gcA   = latLonToVec(lat1, lon1);
    var gcB   = latLonToVec(lat2, lon2);
    var gcOm  = Math.acos(clamp(dot(gcA, gcB), -1, 1));   // Zentralwinkel [0, pi]
    var gcSin = Math.sin(gcOm);
    var gcNearIdent = gcOm < EPS_ANGLE;
    var gcAntipodal = gcOm > Math.PI - EPS_ANGLE;
    var gcT = gcAntipodal ? orthonormalTo(gcA) : null;
    if (gcAntipodal) { warnings.push('antipodal: great-circle route is ambiguous'); }

    var t = depMs;
    while (t < arrMs) {
      var segEnd = Math.min(t + stepMs, arrMs);   // letztes Segment ggf. kuerzer
      var segMs  = segEnd - t;
      var tMid   = t + segMs / 2;                 // Mittelpunkt des Segments
      var f      = (tMid - depMs) / durationMs;   // Anteil in (0,1) entlang Route

      var P;
      if (gcNearIdent) {
        P = normalize(add(scale(gcA, 1 - f), scale(gcB, f)));
      } else if (gcAntipodal) {
        var th = f * Math.PI;
        P = add(scale(gcA, Math.cos(th)), scale(gcT, Math.sin(th)));
      } else {
        var ca = Math.sin((1 - f) * gcOm) / gcSin;
        var cb = Math.sin(f * gcOm) / gcSin;
        P = normalize(add(scale(gcA, ca), scale(gcB, cb)));
      }
      var ll   = vecToLatLon(P);
      var elev = solarElevationDeg(ll[0], ll[1], tMid);

      if (elev >= threshold) {
        dayMs += segMs;
      } else {
        nightMs += segMs;
      }

      steps += 1;
      t = segEnd;
    }

    // 6.4 Konsistenz-Invarianten -------------------------------------------
    var totalMin = durationMs / MS_PER_MINUTE;
    var dayMin   = dayMs   / MS_PER_MINUTE;
    var nightMin = nightMs / MS_PER_MINUTE;

    var dayFraction   = (totalMin > 0) ? dayMin   / totalMin : 0;
    var nightFraction = (totalMin > 0) ? nightMin / totalMin : 0;

    // 6.5 Rueckgabe ---------------------------------------------------------
    return {
      totalMin: totalMin,
      dayMin: dayMin,
      nightMin: nightMin,
      dayFraction: dayFraction,
      nightFraction: nightFraction,
      nightDef: nightDef,
      threshold: threshold,
      steps: steps,
      warnings: warnings
    };
  }

  // ===========================================================================
  // 8/9. Oeffentliche API
  // ===========================================================================
  return {
    computeFlight: computeFlight,
    solarElevationDeg: solarElevationDeg,
    interpolateGreatCircle: interpolateGreatCircle,
    // optional fuer Tests exponiert:
    _internal: {
      latLonToVec: latLonToVec,
      vecToLatLon: vecToLatLon,
      slerp: slerp,
      julianDate: julianDate,
      julianCentury: julianCentury,
      solarDeclinationDeg: solarDeclinationDeg,
      equationOfTimeMin: equationOfTimeMin,
      thresholdForNightDef: thresholdForNightDef,
      clamp: clamp,
      DEG: DEG, RAD: RAD,
      THRESHOLD_CIVIL: THRESHOLD_CIVIL,
      THRESHOLD_SUNSET: THRESHOLD_SUNSET
    }
  };
}));
