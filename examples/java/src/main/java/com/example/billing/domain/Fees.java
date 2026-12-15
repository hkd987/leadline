package com.example.billing.domain;

/** Fees, in cents. Pure: no I/O, no clock. */
public final class Fees {
  private Fees() {}

  /** Monthly advisory fee: 0.25% of the balance, rounded down, capped. */
  public static long calculateFee(long balanceCents, long capCents) {
    if (balanceCents <= 0) {
      return 0;
    }
    long fee = balanceCents / 400;
    return Math.min(fee, capCents);
  }

  /** Late fee for a number of days late: 50 cents a day. */
  public static int lateFee(int daysLate) {
    return daysLate * 50;
  }

  /** Late fee for a number of days late, with a cap. */
  public static int lateFee(int daysLate, int capCents) {
    return Math.min(lateFee(daysLate), capCents);
  }
}
