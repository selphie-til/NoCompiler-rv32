import NoCompiler.RV32.Check

namespace TypedTests.RV32U57

-- For a normal call, callerBudget - calleeBudget must cover the
-- distance from the caller's entry sp to its sp at the call.
private inductive Fits : Nat → List Nat → Nat → Prop where
  | nil (n : Nat) : Fits n [] n
  | cons {budget depth rest final ds} :
      depth + rest ≤ budget → Fits rest ds final → Fits budget (depth :: ds) final

private theorem fits_sum {a b : Nat} {ds : List Nat} (h : Fits a ds b) :
    ds.sum + b ≤ a := by
  induction h with
  | nil => simp
  | cons h _ ih => simp only [List.sum_cons]; omega

-- Partial correctness alone cannot justify keeping a positive stack
-- allocation across a cycle when each entry has a fixed stack budget.
private theorem no_positive_cycle {budget : Nat} {ds : List Nat} (h : 0 < ds.sum) :
    ¬ Fits budget ds budget := by
  intro ok
  have := fits_sum ok
  omega

example (budget : Nat) : ¬ Fits budget [176] budget := no_positive_cycle (by decide)
example (budget : Nat) : ¬ Fits budget [32] budget := no_positive_cycle (by decide)
example (budget : Nat) : Fits budget [0, 0] budget :=
  .cons (rest := budget) (by simp) (.cons (by simp) (.nil budget))

end TypedTests.RV32U57
