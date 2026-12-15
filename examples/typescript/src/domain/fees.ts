/** Monthly advisory fee in cents: 0.25% of the balance, rounded down, capped. */
export function calculateFee(balanceCents: number, capCents: number): number {
  if (balanceCents <= 0) {
    return 0;
  }
  const fee = Math.floor(balanceCents / 400);
  return fee > capCents ? capCents : fee;
}

/** Splits an amount into `parts` shares that differ by at most one cent and sum to the amount. */
export function splitEvenly(amountCents: number, parts: number): number[] {
  const share = Math.floor(amountCents / parts);
  const remainder = amountCents - share * parts;
  const shares: number[] = [];
  for (let i = 0; i < parts; i += 1) {
    shares.push(i < remainder ? share + 1 : share);
  }
  return shares;
}
