// Unicode check behind LEDGER.md's NFC row: every white-space unit that can occur
// in NFC text is inert under NFC, and NFC never makes white space out of other
// text. For each such unit w: it has no canonical decomposition (NFD(w) = w),
// and for every code point p, NFC(p + w) = NFC(p) + w and NFC(w + p) = w + NFC(p),
// so w neither composes with nor reorders around any neighbour. For every other
// code point p, NFD(p) contains no white space. U+2000 and U+2001 are excluded
// because NFC maps them to U+2002 and U+2003, so they never occur in NFC text;
// the check confirms that too. Prints the Unicode version; exits 0 when all hold.
const WS = [9, 10, 11, 12, 13, 32, 160, 5760, 8194, 8195, 8196, 8197, 8198, 8199, 8200, 8201, 8202,
  8232, 8233, 8239, 8287, 12288, 65279];
let bad = 0;
for (const c of [0x2000, 0x2001]) {
  if (String.fromCodePoint(c).normalize('NFC') === String.fromCodePoint(c)) {
    console.log(`U+${c.toString(16)} is NFC-stable`);
    bad += 1;
  }
}
for (const w of WS) {
  const ws = String.fromCharCode(w);
  if (ws.normalize('NFC') !== ws || ws.normalize('NFD') !== ws) {
    console.log(`U+${w.toString(16)} changes under NFC or NFD`);
    bad += 1;
  }
  for (let p = 0; p <= 0x10ffff; p += 1) {
    if (p >= 0xd800 && p <= 0xdfff) continue;
    const ps = String.fromCodePoint(p);
    const np = ps.normalize('NFC');
    if ((ps + ws).normalize('NFC') !== np + ws || (ws + ps).normalize('NFC') !== ws + np) {
      console.log(`U+${w.toString(16)} interacts with U+${p.toString(16)}`);
      bad += 1;
    }
  }
}
const isWs = (u: number): boolean => WS.includes(u) || u === 0x2000 || u === 0x2001;
for (let p = 0; p <= 0x10ffff; p += 1) {
  if ((p >= 0xd800 && p <= 0xdfff) || isWs(p)) continue;
  const d = String.fromCodePoint(p).normalize('NFD');
  for (let i = 0; i < d.length; i += 1) {
    if (isWs(d.charCodeAt(i))) {
      console.log(`U+${p.toString(16)} decomposes to white space`);
      bad += 1;
    }
  }
}
console.log(`unicode ${process.versions.unicode}: ${bad === 0 ? 'all white space inert under NFC' : `${bad} failures`}`);
process.exit(bad === 0 ? 0 : 1);
