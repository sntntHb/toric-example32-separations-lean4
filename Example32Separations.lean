/-!
# Exact Intermediate-Step Separations in Example 3.2 of arXiv:2411.06468

This standalone pure Lean 4 (Init-only, zero external imports) formalization resolves
all ten intermediate-step separations in Example 3.2 (Ternary Decics under the non-lex
monomial order) of:

  C. Goel, S. Hess, S. Kuhlmann,
  "Separating Cones defined by Toric Varieties: Some Properties and Open Problems",
  arXiv:2411.06468 (2024).

Specifically, for the cone filtration
  Sigma_{3,10} = C_0 <= C_1 <= ... <= C_18 = P_{3,10}
defined by the non-lexicographic monomial order on I_{3,5} in Example 3.2, we prove
from first principles over any ordered field F (in particular F = R):
  1. All ten inclusions C_8 < C_9 < C_10 < C_11 < C_12 < C_13 < C_14 < C_15 < C_16 < C_17 < C_18
     are strict, witnessed by ten explicit monomial-square multiples of the Motzkin sextic.
  2. Every form f in C_8 decomposes as a weighted sum of squares plus a PSD form in S_10
     (i.e. a ternary decic of degree at most 2 in X_2).
-/

namespace Example32

/-! ## Section 1: Ordered Fields and Elementary Algebraic Identities -/

class OrderedField (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  lt : F → F → Prop
  add_comm : ∀ a b : F, add a b = add b a
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_comm : ∀ a b : F, mul a b = mul b a
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  zero_ne_one : zero ≠ one
  lt_irrefl : ∀ a : F, ¬ lt a a
  lt_trans : ∀ a b c : F, lt a b → lt b c → lt a c
  lt_total : ∀ a b : F, lt a b ∨ a = b ∨ lt b a
  add_lt_add_left : ∀ a b c : F, lt a b → lt (add c a) (add c b)
  mul_pos : ∀ a b : F, lt zero a → lt zero b → lt zero (mul a b)

section FieldOps

variable {F : Type} [OrderedField F]

def fzero : F := OrderedField.zero
def fone : F := OrderedField.one
def fadd (a b : F) : F := OrderedField.add a b
def fneg (a : F) : F := OrderedField.neg a
def fsub (a b : F) : F := fadd a (fneg b)
def fmul (a b : F) : F := OrderedField.mul a b
def finv (a : F) : F := OrderedField.inv a
def fdiv (a b : F) : F := fmul a (finv b)
def flt (a b : F) : Prop := OrderedField.lt a b
def fle (a b : F) : Prop := OrderedField.lt a b ∨ a = b

def fofNat : Nat → F
  | 0 => fzero
  | n + 1 => fadd (fofNat n) fone

def fpow (a : F) : Nat → F
  | 0 => fone
  | n + 1 => fmul (fpow a n) a

local infixl:65 " +f " => fadd
local infixl:65 " -f " => fsub
local infixl:70 " *f " => fmul
local infixl:70 " /f " => fdiv
local prefix:75 "-f " => fneg
local infix:50 " <f " => flt
local infix:50 " ≤f " => fle

theorem fadd_comm (a b : F) : a +f b = b +f a := OrderedField.add_comm a b
theorem fadd_assoc (a b c : F) : (a +f b) +f c = a +f (b +f c) := OrderedField.add_assoc a b c
theorem fzero_add (a : F) : fzero +f a = a := OrderedField.zero_add a
theorem fadd_zero (a : F) : a +f fzero = a := by rw [fadd_comm, fzero_add]
theorem fadd_left_neg (a : F) : (-f a) +f a = fzero := OrderedField.add_left_neg a
theorem fadd_right_neg (a : F) : a +f (-f a) = fzero := by rw [fadd_comm, fadd_left_neg]
theorem fsub_self (a : F) : a -f a = fzero := fadd_right_neg a
theorem fmul_comm (a b : F) : a *f b = b *f a := OrderedField.mul_comm a b
theorem fmul_assoc (a b c : F) : (a *f b) *f c = a *f (b *f c) := OrderedField.mul_assoc a b c
theorem fone_mul (a : F) : fone *f a = a := OrderedField.one_mul a
theorem fmul_one (a : F) : a *f fone = a := by rw [fmul_comm, fone_mul]
theorem fleft_distrib (a b c : F) : a *f (b +f c) = (a *f b) +f (a *f c) :=
  OrderedField.left_distrib a b c
theorem fright_distrib (a b c : F) : (a +f b) *f c = (a *f c) +f (b *f c) := by
  rw [fmul_comm, fleft_distrib, fmul_comm c a, fmul_comm c b]

theorem fadd_left_cancel {a b c : F} (h : c +f a = c +f b) : a = b := by
  have h1 : (-f c) +f (c +f a) = (-f c) +f (c +f b) := congrArg (fadd (-f c)) h
  rw [← fadd_assoc, ← fadd_assoc, fadd_left_neg, fzero_add, fzero_add] at h1
  exact h1

theorem fadd_right_cancel {a b c : F} (h : a +f c = b +f c) : a = b := by
  rw [fadd_comm a c, fadd_comm b c] at h
  exact fadd_left_cancel h

theorem fmul_zero (a : F) : a *f fzero = fzero := by
  have h : (a *f fzero) +f (a *f fzero) = (a *f fzero) +f fzero := by
    rw [← fleft_distrib, fzero_add, fadd_zero]
  exact fadd_left_cancel h

theorem fzero_mul (a : F) : fzero *f a = fzero := by rw [fmul_comm, fmul_zero]

theorem fneg_eq_of_add_eq_zero {a b : F} (h : a +f b = fzero) : -f a = b := by
  apply fadd_left_cancel (c := a)
  rw [fadd_right_neg, h]

theorem fneg_neg (a : F) : -f (-f a) = a :=
  fneg_eq_of_add_eq_zero (fadd_left_neg a)

theorem fneg_zero : -f (fzero : F) = fzero :=
  fneg_eq_of_add_eq_zero (fzero_add fzero)

theorem fneg_add (a b : F) : -f (a +f b) = (-f a) +f (-f b) := by
  apply fneg_eq_of_add_eq_zero
  calc (a +f b) +f ((-f a) +f (-f b))
      = (a +f (-f a)) +f (b +f (-f b)) := by
          rw [fadd_assoc, ← fadd_assoc b (-f a) (-f b), fadd_comm b (-f a),
              fadd_assoc (-f a) b (-f b), ← fadd_assoc]
    _ = fzero +f fzero := by rw [fadd_right_neg, fadd_right_neg]
    _ = fzero := fzero_add fzero

theorem fmul_neg (a b : F) : a *f (-f b) = -f (a *f b) := by
  symm
  apply fneg_eq_of_add_eq_zero
  rw [← fleft_distrib, fadd_right_neg, fmul_zero]

theorem fneg_mul (a b : F) : (-f a) *f b = -f (a *f b) := by
  rw [fmul_comm, fmul_neg, fmul_comm]

theorem fneg_mul_neg (a b : F) : (-f a) *f (-f b) = a *f b := by
  rw [fneg_mul, fmul_neg, fneg_neg]

theorem fsub_zero (a : F) : a -f fzero = a := by
  unfold fsub; rw [fneg_zero, fadd_zero]

theorem fzero_sub (a : F) : fzero -f a = -f a := by
  unfold fsub; rw [fzero_add]

theorem fsub_add_cancel (a b : F) : (a -f b) +f b = a := by
  unfold fsub; rw [fadd_assoc, fadd_left_neg, fadd_zero]

theorem fadd_sub_cancel (a b : F) : (a +f b) -f b = a := by
  unfold fsub; rw [fadd_assoc, fadd_right_neg, fadd_zero]

theorem fmul_sub (a b c : F) : a *f (b -f c) = (a *f b) -f (a *f c) := by
  unfold fsub; rw [fleft_distrib, fmul_neg]

theorem fsub_mul (a b c : F) : (a -f b) *f c = (a *f c) -f (b *f c) := by
  unfold fsub; rw [fright_distrib, fneg_mul]

theorem fmul_inv_cancel {a : F} (ha : a ≠ fzero) : a *f finv a = fone :=
  OrderedField.mul_inv_cancel a ha

theorem finv_mul_cancel {a : F} (ha : a ≠ fzero) : finv a *f a = fone := by
  rw [fmul_comm]; exact fmul_inv_cancel ha

theorem fdiv_mul_cancel {a b : F} (hb : b ≠ fzero) : (a /f b) *f b = a := by
  unfold fdiv; rw [fmul_assoc, finv_mul_cancel hb, fmul_one]

theorem fmul_div_cancel {a b : F} (hb : b ≠ fzero) : b *f (a /f b) = a := by
  rw [fmul_comm]; exact fdiv_mul_cancel hb

/-! ### Order Lemmas -/

theorem flt_irrefl (a : F) : ¬ (a <f a) := OrderedField.lt_irrefl a
theorem flt_trans {a b c : F} : a <f b → b <f c → a <f c := OrderedField.lt_trans a b c
theorem flt_asymm {a b : F} (h : a <f b) : ¬ (b <f a) :=
  fun h2 => flt_irrefl a (flt_trans h h2)
theorem flt_ne {a b : F} (h : a <f b) : a ≠ b :=
  fun heq => flt_irrefl a (heq ▸ h)
theorem flt_ne' {a b : F} (h : a <f b) : b ≠ a :=
  fun heq => flt_irrefl a (heq ▸ h)

theorem fle_refl (a : F) : a ≤f a := Or.inr rfl
theorem fle_of_lt {a b : F} (h : a <f b) : a ≤f b := Or.inl h

theorem fle_trans {a b c : F} (h1 : a ≤f b) (h2 : b ≤f c) : a ≤f c := by
  rcases h1 with h1 | rfl
  · rcases h2 with h2 | rfl
    · exact Or.inl (flt_trans h1 h2)
    · exact Or.inl h1
  · exact h2

theorem flt_of_lt_of_le {a b c : F} (h1 : a <f b) (h2 : b ≤f c) : a <f c := by
  rcases h2 with h2 | rfl
  · exact flt_trans h1 h2
  · exact h1

theorem flt_of_le_of_lt {a b c : F} (h1 : a ≤f b) (h2 : b <f c) : a <f c := by
  rcases h1 with h1 | rfl
  · exact flt_trans h1 h2
  · exact h2

instance : Trans (fle (F := F)) (fle (F := F)) (fle (F := F)) := ⟨fle_trans⟩
instance : Trans (flt (F := F)) (fle (F := F)) (flt (F := F)) := ⟨fun h1 h2 => flt_of_lt_of_le h1 h2⟩
instance : Trans (fle (F := F)) (flt (F := F)) (flt (F := F)) := ⟨fun h1 h2 => flt_of_le_of_lt h1 h2⟩
instance : Trans (flt (F := F)) (flt (F := F)) (flt (F := F)) := ⟨flt_trans⟩

theorem fle_antisymm {a b : F} (h1 : a ≤f b) (h2 : b ≤f a) : a = b := by
  rcases h1 with h1 | h1
  · rcases h2 with h2 | h2
    · exact False.elim (flt_asymm h1 h2)
    · exact h2.symm
  · exact h1

theorem fnot_lt_of_le {a b : F} (h : a ≤f b) : ¬ (b <f a) := by
  rcases h with h | rfl
  · exact flt_asymm h
  · exact flt_irrefl a

theorem fnot_le_of_lt {a b : F} (h : a <f b) : ¬ (b ≤f a) := by
  intro h2
  exact fnot_lt_of_le h2 h

theorem fle_of_not_lt {a b : F} (h : ¬ (b <f a)) : a ≤f b := by
  rcases OrderedField.lt_total a b with h1 | h2 | h3
  · exact Or.inl h1
  · exact Or.inr h2
  · exact False.elim (h h3)

theorem fadd_lt_add_left {a b : F} (h : a <f b) (c : F) : c +f a <f c +f b :=
  OrderedField.add_lt_add_left a b c h

theorem fadd_lt_add_right {a b : F} (h : a <f b) (c : F) : a +f c <f b +f c := by
  rw [fadd_comm a c, fadd_comm b c]; exact fadd_lt_add_left h c

theorem fadd_le_add_left {a b : F} (h : a ≤f b) (c : F) : c +f a ≤f c +f b := by
  rcases h with h | rfl
  · exact Or.inl (fadd_lt_add_left h c)
  · exact fle_refl _

theorem fadd_le_add_right {a b : F} (h : a ≤f b) (c : F) : a +f c ≤f b +f c := by
  rw [fadd_comm a c, fadd_comm b c]; exact fadd_le_add_left h c

theorem fadd_le_add {a b c d : F} (h1 : a ≤f b) (h2 : c ≤f d) : a +f c ≤f b +f d :=
  fle_trans (fadd_le_add_right h1 c) (fadd_le_add_left h2 b)

theorem fadd_lt_add {a b c d : F} (h1 : a <f b) (h2 : c <f d) : a +f c <f b +f d :=
  flt_trans (fadd_lt_add_right h1 c) (fadd_lt_add_left h2 b)

theorem fadd_nonneg {a b : F} (ha : fzero ≤f a) (hb : fzero ≤f b) : fzero ≤f a +f b := by
  have h := fadd_le_add ha hb
  rw [fzero_add] at h; exact h

theorem fadd_pos {a b : F} (ha : fzero <f a) (hb : fzero <f b) : fzero <f a +f b := by
  have h := fadd_lt_add ha hb
  rw [fzero_add] at h; exact h

theorem fadd_pos_of_pos_of_nonneg {a b : F} (ha : fzero <f a) (hb : fzero ≤f b) : fzero <f a +f b := by
  have h1 : fzero +f fzero <f a +f fzero := fadd_lt_add_right ha fzero
  have h2 : a +f fzero ≤f a +f b := fadd_le_add_left hb a
  rw [fzero_add] at h1
  exact flt_of_lt_of_le h1 h2

theorem fsub_pos_iff {a b : F} : fzero <f a -f b ↔ b <f a := by
  constructor
  · intro h
    have h1 := fadd_lt_add_right h b
    rw [fzero_add, fsub_add_cancel] at h1
    exact h1
  · intro h
    have h1 := fadd_lt_add_right h (-f b)
    rw [fadd_right_neg] at h1
    exact h1

theorem fsub_nonneg_iff {a b : F} : fzero ≤f a -f b ↔ b ≤f a := by
  constructor
  · intro h
    rcases h with h | h
    · exact Or.inl (fsub_pos_iff.mp h)
    · right
      have h1 : fzero +f b = (a -f b) +f b := congrArg (fun x => x +f b) h
      rw [fzero_add, fsub_add_cancel] at h1
      exact h1
  · intro h
    rcases h with h | rfl
    · exact Or.inl (fsub_pos_iff.mpr h)
    · rw [fsub_self]; exact fle_refl fzero

theorem fneg_pos_iff {a : F} : fzero <f -f a ↔ a <f fzero := by
  have h := fsub_pos_iff (a := fzero) (b := a)
  rw [fzero_sub] at h
  exact h

theorem fneg_lt_neg {a b : F} (h : a <f b) : -f b <f -f a := by
  have h1 := fadd_lt_add_left h (-f a)
  rw [fadd_left_neg] at h1
  have h2 := fadd_lt_add_right h1 (-f b)
  rw [fzero_add, fadd_assoc, fadd_right_neg, fadd_zero] at h2
  exact h2

theorem fneg_le_neg {a b : F} (h : a ≤f b) : -f b ≤f -f a := by
  rcases h with h | rfl
  · exact Or.inl (fneg_lt_neg h)
  · exact fle_refl _

theorem fmul_pos {a b : F} (ha : fzero <f a) (hb : fzero <f b) : fzero <f a *f b :=
  OrderedField.mul_pos a b ha hb

theorem fmul_nonneg {a b : F} (ha : fzero ≤f a) (hb : fzero ≤f b) : fzero ≤f a *f b := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact Or.inl (fmul_pos ha hb)
    · rw [fmul_zero]; exact fle_refl fzero
  · rw [fzero_mul]; exact fle_refl fzero

theorem fmul_lt_mul_of_pos_left {a b c : F} (h : a <f b) (hc : fzero <f c) : c *f a <f c *f b := by
  apply fsub_pos_iff.mp
  rw [← fmul_sub]
  exact fmul_pos hc (fsub_pos_iff.mpr h)

theorem fmul_lt_mul_of_pos_right {a b c : F} (h : a <f b) (hc : fzero <f c) : a *f c <f b *f c := by
  rw [fmul_comm a c, fmul_comm b c]; exact fmul_lt_mul_of_pos_left h hc

theorem fmul_le_mul_of_nonneg_left {a b c : F} (h : a ≤f b) (hc : fzero ≤f c) : c *f a ≤f c *f b := by
  apply fsub_nonneg_iff.mp
  rw [← fmul_sub]
  exact fmul_nonneg hc (fsub_nonneg_iff.mpr h)

theorem fmul_le_mul_of_nonneg_right {a b c : F} (h : a ≤f b) (hc : fzero ≤f c) : a *f c ≤f b *f c := by
  rw [fmul_comm a c, fmul_comm b c]; exact fmul_le_mul_of_nonneg_left h hc

theorem fsq_nonneg (a : F) : fzero ≤f a *f a := by
  rcases OrderedField.lt_total fzero a with h | h | h
  · exact Or.inl (fmul_pos h h)
  · rw [← h, fzero_mul]; exact fle_refl fzero
  · have hneg : fzero <f -f a := fneg_pos_iff.mpr h
    have hsq : fzero <f (-f a) *f (-f a) := fmul_pos hneg hneg
    rw [fneg_mul_neg] at hsq
    exact Or.inl hsq

theorem fsq_pos {a : F} (ha : a ≠ fzero) : fzero <f a *f a := by
  rcases OrderedField.lt_total fzero a with h | h | h
  · exact fmul_pos h h
  · exact False.elim (ha h.symm)
  · have hneg : fzero <f -f a := fneg_pos_iff.mpr h
    have hsq := fmul_pos hneg hneg
    rw [fneg_mul_neg] at hsq
    exact hsq

theorem fzero_lt_one : (fzero : F) <f fone := by
  have h := fsq_pos (a := (fone : F)) (OrderedField.zero_ne_one.symm)
  rw [fone_mul] at h
  exact h

theorem finv_pos {a : F} (ha : fzero <f a) : fzero <f finv a := by
  rcases OrderedField.lt_total fzero (finv a) with h | h | h
  · exact h
  · have h1 := fmul_inv_cancel (flt_ne' ha)
    rw [← h, fmul_zero] at h1
    exact False.elim (OrderedField.zero_ne_one h1)
  · have hneg : fzero <f -f (finv a) := fneg_pos_iff.mpr h
    have h2 := fmul_pos ha hneg
    rw [fmul_neg, fmul_inv_cancel (flt_ne' ha)] at h2
    have h3 := fneg_pos_iff.mp h2
    exact False.elim (flt_asymm fzero_lt_one h3)

theorem fdiv_pos {a b : F} (ha : fzero <f a) (hb : fzero <f b) : fzero <f a /f b :=
  fmul_pos ha (finv_pos hb)

theorem fdiv_nonneg {a b : F} (ha : fzero ≤f a) (hb : fzero <f b) : fzero ≤f a /f b :=
  fmul_nonneg ha (fle_of_lt (finv_pos hb))

theorem fofNat_pos {n : Nat} (hn : 0 < n) : (fzero : F) <f fofNat n := by
  induction n with
  | zero => exact False.elim (Nat.lt_irrefl 0 hn)
  | succ k ih =>
    cases k with
    | zero =>
      change fzero <f fzero +f fone
      rw [fzero_add]; exact fzero_lt_one
    | succ m =>
      change fzero <f fofNat (m + 1) +f fone
      exact fadd_pos (ih (Nat.zero_lt_succ m)) fzero_lt_one

theorem fofNat_nonneg (n : Nat) : (fzero : F) ≤f fofNat n := by
  cases n with
  | zero => exact fle_refl fzero
  | succ k => exact fle_of_lt (fofNat_pos (Nat.zero_lt_succ k))

theorem fpow_add (a : F) (m n : Nat) : fpow a (m + n) = fpow a m *f fpow a n := by
  induction n with
  | zero => simp [fpow, fmul_one]
  | succ k ih =>
    rw [Nat.add_succ, fpow, fpow, ih, fmul_assoc]

theorem fpow_mul (a : F) (m n : Nat) : fpow a (m * n) = fpow (fpow a m) n := by
  induction n with
  | zero => simp [fpow]
  | succ k ih =>
    rw [Nat.mul_succ, fpow_add, fpow, ih]

theorem fmul_pow (a b : F) (n : Nat) : fpow (a *f b) n = fpow a n *f fpow b n := by
  induction n with
  | zero => simp [fpow, fone_mul]
  | succ k ih =>
    simp only [fpow]
    rw [ih]
    calc (fpow a k *f fpow b k) *f (a *f b)
        = fpow a k *f (fpow b k *f (a *f b)) := fmul_assoc _ _ _
      _ = fpow a k *f ((fpow b k *f a) *f b) := by rw [← fmul_assoc (fpow b k) a b]
      _ = fpow a k *f ((a *f fpow b k) *f b) := by rw [fmul_comm (fpow b k) a]
      _ = fpow a k *f (a *f (fpow b k *f b)) := by rw [fmul_assoc a (fpow b k) b]
      _ = (fpow a k *f a) *f (fpow b k *f b) := (fmul_assoc _ _ _).symm

theorem fpow_nonneg {a : F} (ha : fzero ≤f a) (n : Nat) : fzero ≤f fpow a n := by
  induction n with
  | zero => exact fle_of_lt fzero_lt_one
  | succ k ih => exact fmul_nonneg ih ha

theorem fpow_pos {a : F} (ha : fzero <f a) (n : Nat) : fzero <f fpow a n := by
  induction n with
  | zero => exact fzero_lt_one
  | succ k ih => exact fmul_pos ih ha

theorem fone_le_pow {a : F} (ha : fone ≤f a) (n : Nat) : fone ≤f fpow a n := by
  induction n with
  | zero => exact fle_refl fone
  | succ k ih =>
    have h0 : (fzero : F) ≤f fone := fle_of_lt fzero_lt_one
    have h1 : fone *f fone ≤f fpow a k *f a :=
      fle_trans (fmul_le_mul_of_nonneg_right ih h0)
                (fmul_le_mul_of_nonneg_left ha (fle_trans h0 ih))
    rw [fone_mul] at h1
    exact h1

theorem fpow_le_pow {a : F} (ha : fone ≤f a) {m n : Nat} (hmn : m ≤ n) :
    fpow a m ≤f fpow a n := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  rw [fpow_add]
  have h1 : fone ≤f fpow a d := fone_le_pow ha d
  have h0 : fzero ≤f fpow a m := fpow_nonneg (fle_trans (fle_of_lt fzero_lt_one) ha) m
  have h2 := fmul_le_mul_of_nonneg_left h1 h0
  rw [fmul_one] at h2
  exact h2

theorem fpow_two (a : F) : fpow a 2 = a *f a := by
  simp [fpow, fone_mul]

theorem fpow_three (a : F) : fpow a 3 = (a *f a) *f a := by
  simp [fpow, fone_mul]

/-! ### 3-Term Polynomial AM-GM Identity -/

theorem fmul_lt_mul_pos {a b c d : F} (h1 : a <f b) (h2 : c <f d)
    (ha : fzero <f a) (hd : fzero <f d) : a *f c <f b *f d := by
  have hb : fzero <f b := flt_trans ha h1
  exact flt_trans (fmul_lt_mul_of_pos_left h2 ha) (fmul_lt_mul_of_pos_right h1 hd)

theorem fmul_eq_zero_iff {a b : F} : a *f b = fzero ↔ a = fzero ∨ b = fzero := by
  constructor
  · intro h
    by_cases ha : a = fzero
    · exact Or.inl ha
    · right
      have h1 : finv a *f (a *f b) = finv a *f fzero := congrArg (fmul (finv a)) h
      rw [← fmul_assoc, finv_mul_cancel ha, fone_mul, fmul_zero] at h1
      exact h1
  · intro h
    rcases h with rfl | rfl
    · exact fzero_mul b
    · exact fmul_zero a

theorem fdiv_le_iff {a b c : F} (hb : fzero <f b) : a /f b ≤f c ↔ a ≤f c *f b := by
  constructor
  · intro h
    have h1 := fmul_le_mul_of_nonneg_right h (fle_of_lt hb)
    rw [fdiv_mul_cancel (flt_ne' hb)] at h1
    exact h1
  · intro h
    have h1 := fmul_le_mul_of_nonneg_right h (fle_of_lt (finv_pos hb))
    rw [fmul_assoc, fmul_inv_cancel (flt_ne' hb), fmul_one] at h1
    exact h1

theorem fle_div_iff {a b c : F} (hb : fzero <f b) : c ≤f a /f b ↔ c *f b ≤f a := by
  constructor
  · intro h
    have h1 := fmul_le_mul_of_nonneg_right h (fle_of_lt hb)
    rw [fdiv_mul_cancel (flt_ne' hb)] at h1
    exact h1
  · intro h
    have h1 := fmul_le_mul_of_nonneg_right h (fle_of_lt (finv_pos hb))
    rw [fmul_assoc, fmul_inv_cancel (flt_ne' hb), fmul_one] at h1
    exact h1

theorem fofNat_two : (fofNat 2 : F) = fone +f fone := by
  change (fzero +f fone) +f fone = fone +f fone; rw [fzero_add]

theorem fofNat_three : (fofNat 3 : F) = fone +f fone +f fone := by
  change fofNat 2 +f fone = fone +f fone +f fone; rw [fofNat_two]

/-! ### 3-Term AM-GM Inequality -/

private theorem am_gm_3_ordered {x y z c : F}
    (hy : fzero <f y) (hc : fzero <f c)
    (hxc : x ≤f c) (hcz : c ≤f z) (hprod : x *f y *f z = fpow c 3) :
    fofNat 3 *f c ≤f x +f y +f z := by
  -- Step 1: (c - x) * (z - c) >= 0 implies c + (x * z) / c <= x + z
  have h1 : fzero ≤f (c -f x) *f (z -f c) :=
    fmul_nonneg (fsub_nonneg_iff.mpr hxc) (fsub_nonneg_iff.mpr hcz)
  have h1_id : (c -f x) *f (z -f c) = (c *f (x +f z) -f c *f c) -f x *f z := by
    rw [fsub_mul, fmul_sub, fmul_sub, fleft_distrib, fmul_comm x c]
    unfold fsub
    rw [fneg_add, fneg_neg, fadd_assoc, fadd_assoc]
    calc c *f z +f (-f (c *f c) +f (-f (x *f z) +f c *f x))
        = c *f z +f (-f (c *f c) +f (c *f x +f -f (x *f z))) := by
            rw [fadd_comm (-f (x *f z)) (c *f x)]
      _ = c *f z +f (c *f x +f (-f (c *f c) +f -f (x *f z))) := by
            rw [← fadd_assoc (-f (c *f c)) (c *f x), fadd_comm (-f (c *f c)) (c *f x), fadd_assoc]
      _ = (c *f z +f c *f x) +f (-f (c *f c) +f -f (x *f z)) := (fadd_assoc _ _ _).symm
      _ = (c *f x +f c *f z) +f (-f (c *f c) +f -f (x *f z)) := by rw [fadd_comm (c *f z) (c *f x)]
  have h1_le : c *f c +f x *f z ≤f c *f (x +f z) := by
    rw [h1_id] at h1
    have h1a := fsub_nonneg_iff.mp h1
    have h1b := fadd_le_add_right h1a (c *f c)
    rw [fsub_add_cancel, fadd_comm (x *f z) (c *f c)] at h1b
    exact h1b
  have hstep1 : c +f (x *f z) /f c ≤f x +f z := by
    have hmul : (c +f (x *f z) /f c) *f c ≤f (x +f z) *f c := by
      rw [fright_distrib, fdiv_mul_cancel (flt_ne' hc), fmul_comm (x +f z) c]
      exact h1_le
    have hdiv := fmul_le_mul_of_nonneg_right hmul (fle_of_lt (finv_pos hc))
    rw [fmul_assoc, fmul_inv_cancel (flt_ne' hc), fmul_one,
        fmul_assoc, fmul_inv_cancel (flt_ne' hc), fmul_one] at hdiv
    exact hdiv
  -- Step 2: (y - c)^2 >= 0 implies 2 * c <= y + (x * z) / c
  have h2 : fzero ≤f (y -f c) *f (y -f c) := fsq_nonneg (y -f c)
  have hprod_div : y *f ((x *f z) /f c) = c *f c := by
    have hne : c ≠ fzero := flt_ne' hc
    calc y *f ((x *f z) /f c)
        = (x *f y *f z) /f c := by
            unfold fdiv
            rw [← fmul_assoc, fmul_comm y (x *f z), fmul_assoc x z y, fmul_comm z y, ← fmul_assoc]
      _ = ((c *f c) *f c) /f c := by rw [hprod, fpow_three]
      _ = c *f c := by unfold fdiv; rw [fmul_assoc (c *f c) c (finv c), fmul_inv_cancel hne, fmul_one]
  have h2_id : (y -f c) *f (y -f c) = y *f (y +f (x *f z) /f c) -f (fofNat 2 *f c) *f y := by
    rw [fsub_mul, fmul_sub, fmul_sub, fleft_distrib, hprod_div, fofNat_two,
        fright_distrib, fone_mul, fright_distrib, fmul_comm c y]
    unfold fsub
    rw [fneg_add, fneg_neg, fadd_assoc, fadd_assoc]
    calc y *f y +f (-f (y *f c) +f (-f (y *f c) +f c *f c))
        = y *f y +f (-f (y *f c) +f (c *f c +f -f (y *f c))) := by
            rw [fadd_comm (-f (y *f c)) (c *f c)]
      _ = y *f y +f (c *f c +f (-f (y *f c) +f -f (y *f c))) := by
            rw [← fadd_assoc (-f (y *f c)) (c *f c), fadd_comm (-f (y *f c)) (c *f c), fadd_assoc]
      _ = y *f y +f (c *f c +f -f (y *f c +f y *f c)) := by rw [fneg_add]
  have hstep2 : fofNat 2 *f c ≤f y +f (x *f z) /f c := by
    rw [h2_id] at h2
    have h2a := fsub_nonneg_iff.mp h2
    have h2b := fmul_le_mul_of_nonneg_right h2a (fle_of_lt (finv_pos hy))
    rw [fmul_assoc (fofNat 2 *f c) y (finv y), fmul_inv_cancel (flt_ne' hy), fmul_one] at h2b
    rw [fmul_comm y (y +f (x *f z) /f c), fmul_assoc, fmul_inv_cancel (flt_ne' hy), fmul_one] at h2b
    exact h2b
  -- Combine Step 1 and Step 2:
  have hcomb : c +f (fofNat 2 *f c) ≤f x +f z +f y := by
    have hsum := fadd_le_add hstep1 hstep2
    have hcancel : (c +f fofNat 2 *f c) +f (x *f z) /f c ≤f (x +f z +f y) +f (x *f z) /f c := by
      have hl : (c +f (x *f z) /f c) +f fofNat 2 *f c = (c +f fofNat 2 *f c) +f (x *f z) /f c := by
        rw [fadd_assoc, fadd_comm ((x *f z) /f c) (fofNat 2 *f c), ← fadd_assoc]
      have hr : (x +f z) +f (y +f (x *f z) /f c) = (x +f z +f y) +f (x *f z) /f c := by
        rw [← fadd_assoc]
      rw [← hl, ← hr]
      exact hsum
    have hsub := fadd_le_add_right hcancel (-f ((x *f z) /f c))
    rw [fadd_assoc, fadd_right_neg, fadd_zero, fadd_assoc, fadd_right_neg, fadd_zero] at hsub
    exact hsub
  have hlhs : fofNat 3 *f c = c +f fofNat 2 *f c := by
    rw [fofNat_three, fofNat_two, fright_distrib, fright_distrib, fone_mul]
    rw [fadd_comm (c +f c) c]
  have hrhs : x +f z +f y = x +f y +f z := by
    rw [fadd_assoc, fadd_comm z y, ← fadd_assoc]
  rw [hlhs, ← hrhs]
  exact hcomb

theorem am_gm_3 {u v w c : F}
    (hu : fzero ≤f u) (hv : fzero ≤f v) (hw : fzero ≤f w) (hc : fzero ≤f c)
    (hprod : u *f v *f w = fpow c 3) :
    fofNat 3 *f c ≤f u +f v +f w := by
  rcases hc with hc | rfl
  · -- c > 0 implies u, v, w > 0
    have hc3_pos : fzero <f fpow c 3 := fpow_pos hc 3
    have hne : u *f v *f w ≠ fzero := by rw [hprod]; exact flt_ne' hc3_pos
    have hu_pos : fzero <f u := by
      rcases hu with h | rfl
      · exact h
      · rw [fzero_mul, fzero_mul] at hne; exact False.elim (hne rfl)
    have hv_pos : fzero <f v := by
      rcases hv with h | rfl
      · exact h
      · rw [fmul_zero, fzero_mul] at hne; exact False.elim (hne rfl)
    have hw_pos : fzero <f w := by
      rcases hw with h | rfl
      · exact h
      · rw [fmul_zero] at hne; exact False.elim (hne rfl)
    -- Case split on comparing u, v, w to c
    by_cases huc : u ≤f c
    · by_cases hcw : c ≤f w
      · exact am_gm_3_ordered hv_pos hc huc hcw hprod
      · have hwc : w <f c := by
          rcases OrderedField.lt_total w c with h | h | h
          · exact h
          · exact False.elim (hcw (h ▸ fle_refl c))
          · exact False.elim (hcw (fle_of_lt h))
        by_cases hcv : c ≤f v
        · have hperm : u *f w *f v = fpow c 3 := by
            rw [fmul_assoc, fmul_comm w v, ← fmul_assoc]; exact hprod
          have hres := am_gm_3_ordered hw_pos hc huc hcv hperm
          rw [fadd_assoc, fadd_comm w v, ← fadd_assoc] at hres
          exact hres
        · -- u <= c, v < c, w < c implies u*v*w < c^3, contradiction!
          have hvc : v <f c := by
            rcases OrderedField.lt_total v c with h | h | h
            · exact h
            · exact False.elim (hcv (h ▸ fle_refl c))
            · exact False.elim (hcv (fle_of_lt h))
          have huv : u *f v <f c *f c :=
            flt_of_le_of_lt (fmul_le_mul_of_nonneg_right huc (fle_of_lt hv_pos))
                            (fmul_lt_mul_of_pos_left hvc hc)
          have huvw : (u *f v) *f w <f (c *f c) *f c :=
            fmul_lt_mul_pos huv hwc (fmul_pos hu_pos hv_pos) hc
          rw [hprod, fpow_three] at huvw
          exact False.elim (flt_irrefl _ huvw)
    · have hcu : c <f u := by
        rcases OrderedField.lt_total c u with h | rfl | h
        · exact h
        · exact False.elim (huc (fle_refl c))
        · exact False.elim (huc (fle_of_lt h))
      by_cases hvc : v ≤f c
      · have hperm : v *f w *f u = fpow c 3 := by
          rw [fmul_comm (v *f w) u, ← fmul_assoc]; exact hprod
        have hres := am_gm_3_ordered hw_pos hc hvc (fle_of_lt hcu) hperm
        rw [fadd_comm (v +f w) u, ← fadd_assoc] at hres
        exact hres
      · have hcv : c <f v := by
          rcases OrderedField.lt_total c v with h | rfl | h
          · exact h
          · exact False.elim (hvc (fle_refl c))
          · exact False.elim (hvc (fle_of_lt h))
        by_cases hwc : w ≤f c
        · have hperm : w *f v *f u = fpow c 3 := by
            rw [fmul_comm w v, fmul_comm (v *f w) u, ← fmul_assoc]; exact hprod
          have hres := am_gm_3_ordered hv_pos hc hwc (fle_of_lt hcu) hperm
          rw [fadd_comm w v, fadd_comm (v +f w) u, ← fadd_assoc] at hres
          exact hres
        · -- c < u, c < v, c < w implies c^3 < u*v*w, contradiction!
          have hcw : c <f w := by
            rcases OrderedField.lt_total c w with h | rfl | h
            · exact h
            · exact False.elim (hwc (fle_refl c))
            · exact False.elim (hwc (fle_of_lt h))
          have huv : c *f c <f u *f v := fmul_lt_mul_pos hcu hcv hc hv_pos
          have huvw : (c *f c) *f c <f (u *f v) *f w :=
            fmul_lt_mul_pos huv hcw (fmul_pos hc hc) hw_pos
          rw [hprod, fpow_three] at huvw
          exact False.elim (flt_irrefl _ huvw)
  · rw [fmul_zero]
    exact fadd_nonneg (fadd_nonneg hu hv) hw

theorem am_gm_3_sq {a b j c : F} (h : a *f b *f j = fpow c 3) :
    fzero ≤f a *f a +f b *f b +f j *f j -f fofNat 3 *f (c *f c) := by
  apply fsub_nonneg_iff.mpr
  apply am_gm_3 (fsq_nonneg a) (fsq_nonneg b) (fsq_nonneg j) (fsq_nonneg c)
  have h1 : (a *f a) *f (b *f b) *f (j *f j) = (a *f b *f j) *f (a *f b *f j) := by
    have hsq2 : ∀ x y : F, (x *f x) *f (y *f y) = (x *f y) *f (x *f y) := fun x y => by
      calc (x *f x) *f (y *f y)
          = x *f (x *f (y *f y)) := fmul_assoc _ _ _
        _ = x *f ((x *f y) *f y) := by rw [← fmul_assoc x y y]
        _ = x *f ((y *f x) *f y) := by rw [fmul_comm x y]
        _ = x *f (y *f (x *f y)) := by rw [fmul_assoc y x y]
        _ = (x *f y) *f (x *f y) := (fmul_assoc _ _ _).symm
    rw [hsq2 a b, hsq2 (a *f b) j]
  rw [h1, h, ← fpow_two, ← fpow_mul, ← fpow_two, ← fpow_mul]

/-! ## Section 2: Absolute Value, Finite Sums, and Univariate Dominance -/

noncomputable def fabs (a : F) : F :=
  if Classical.propDecidable (a <f fzero) |>.decide then -f a else a

theorem fabs_of_lt_zero {a : F} (h : a <f fzero) : fabs a = -f a := by
  unfold fabs; simp [h]

theorem fabs_of_nonneg {a : F} (h : fzero ≤f a) : fabs a = a := by
  unfold fabs
  have hnot : ¬ (a <f fzero) := fnot_lt_of_le h
  simp [hnot]

theorem fabs_nonneg (a : F) : fzero ≤f fabs a := by
  by_cases h : a <f fzero
  · rw [fabs_of_lt_zero h]; exact fle_of_lt (fneg_pos_iff.mpr h)
  · have hge := fle_of_not_lt h
    rw [fabs_of_nonneg hge]; exact hge

theorem fabs_pos_of_ne_zero {a : F} (ha : a ≠ fzero) : fzero <f fabs a := by
  rcases OrderedField.lt_total a fzero with h | h | h
  · rw [fabs_of_lt_zero h]; exact fneg_pos_iff.mpr h
  · exact False.elim (ha h)
  · rw [fabs_of_nonneg (fle_of_lt h)]; exact h

theorem fle_fabs (a : F) : a ≤f fabs a := by
  by_cases h : a <f fzero
  · rw [fabs_of_lt_zero h]
    exact fle_of_lt (flt_trans h (fneg_pos_iff.mpr h))
  · rw [fabs_of_nonneg (fle_of_not_lt h)]; exact fle_refl a

theorem fneg_le_fabs (a : F) : -f a ≤f fabs a := by
  by_cases h : a <f fzero
  · rw [fabs_of_lt_zero h]; exact fle_refl _
  · have hge := fle_of_not_lt h
    rw [fabs_of_nonneg hge]
    have hneg : -f a ≤f fzero := by
      rcases hge with h1 | rfl
      · have h2 := fneg_lt_neg h1
        rw [fneg_zero] at h2; exact fle_of_lt h2
      · rw [fneg_zero]; exact fle_refl fzero
    exact fle_trans hneg hge

theorem fabs_neg (a : F) : fabs (-f a) = fabs a := by
  rcases OrderedField.lt_total a fzero with h | rfl | h
  · rw [fabs_of_lt_zero h, fabs_of_nonneg (fle_of_lt (fneg_pos_iff.mpr h))]
  · rw [fneg_zero]
  · have hneg : -f a <f fzero := by
      have h1 := fneg_lt_neg h; rw [fneg_zero] at h1; exact h1
    rw [fabs_of_lt_zero hneg, fneg_neg, fabs_of_nonneg (fle_of_lt h)]

theorem fabs_sq (a : F) : fabs a *f fabs a = a *f a := by
  by_cases h : a <f fzero
  · rw [fabs_of_lt_zero h, fneg_mul_neg]
  · rw [fabs_of_nonneg (fle_of_not_lt h)]

theorem fabs_mul_of_nonneg {a b : F} (hb : fzero ≤f b) : fabs (a *f b) = fabs a *f b := by
  rcases hb with hb | rfl
  · rcases OrderedField.lt_total a fzero with ha | rfl | ha
    · have hab : a *f b <f fzero := by
        have h1 := fmul_pos (fneg_pos_iff.mpr ha) hb
        rw [fneg_mul] at h1; exact fneg_pos_iff.mp h1
      rw [fabs_of_lt_zero hab, fabs_of_lt_zero ha, fneg_mul]
    · rw [fzero_mul, fabs_of_nonneg (fle_refl fzero), fzero_mul]
    · rw [fabs_of_nonneg (fle_of_lt (fmul_pos ha hb)), fabs_of_nonneg (fle_of_lt ha)]
  · rw [fmul_zero, fmul_zero, fabs_of_nonneg (fle_refl fzero)]

theorem fabs_add_le (a b : F) : fabs (a +f b) ≤f fabs a +f fabs b := by
  by_cases h : a +f b <f fzero
  · rw [fabs_of_lt_zero h, fneg_add]
    exact fadd_le_add (fneg_le_fabs a) (fneg_le_fabs b)
  · rw [fabs_of_nonneg (fle_of_not_lt h)]
    exact fadd_le_add (fle_fabs a) (fle_fabs b)

theorem fabs_sub_le (a b : F) : fabs a -f fabs b ≤f fabs (a +f b) := by
  have h1 : fabs a ≤f fabs (a +f b) +f fabs b := by
    calc fabs a
        = fabs ((a +f b) +f (-f b)) := by rw [fadd_assoc, fadd_right_neg, fadd_zero]
      _ ≤f fabs (a +f b) +f fabs (-f b) := fabs_add_le _ _
      _ = fabs (a +f b) +f fabs b := by rw [fabs_neg]
  have h2 := fadd_le_add_right h1 (-f fabs b)
  rw [fadd_assoc, fadd_right_neg, fadd_zero] at h2
  exact h2

noncomputable def fmax (a b : F) : F :=
  if Classical.propDecidable (a <f b) |>.decide then b else a

theorem fle_fmax_left (a b : F) : a ≤f fmax a b := by
  unfold fmax
  by_cases h : a <f b
  · simp [h]; exact fle_of_lt h
  · simp [h]; exact fle_refl a

theorem fle_fmax_right (a b : F) : b ≤f fmax a b := by
  unfold fmax
  by_cases h : a <f b
  · simp [h]; exact fle_refl b
  · simp [h]; exact fle_of_not_lt h

/-! ### Finite Sums over `Nat` and `List` -/

def sumNat : Nat → (Nat → F) → F
  | 0, _ => fzero
  | n + 1, g => sumNat n g +f g n

theorem sumNat_congr {n : Nat} {g1 g2 : Nat → F} (h : ∀ k, k < n → g1 k = g2 k) :
    sumNat n g1 = sumNat n g2 := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [sumNat]
    rw [ih (fun k hk => h k (Nat.lt_succ_of_lt hk)), h m (Nat.lt_succ_self m)]

theorem sumNat_zero (n : Nat) : sumNat n (fun _ => (fzero : F)) = fzero := by
  induction n with
  | zero => rfl
  | succ m ih => simp only [sumNat, ih, fadd_zero]

theorem sumNat_add (n : Nat) (g1 g2 : Nat → F) :
    sumNat n (fun k => g1 k +f g2 k) = sumNat n g1 +f sumNat n g2 := by
  induction n with
  | zero => simp [sumNat, fzero_add]
  | succ m ih =>
    simp only [sumNat, ih]
    calc (sumNat m g1 +f sumNat m g2) +f (g1 m +f g2 m)
        = sumNat m g1 +f (sumNat m g2 +f (g1 m +f g2 m)) := fadd_assoc _ _ _
      _ = sumNat m g1 +f ((sumNat m g2 +f g1 m) +f g2 m) := by rw [← fadd_assoc (sumNat m g2)]
      _ = sumNat m g1 +f ((g1 m +f sumNat m g2) +f g2 m) := by rw [fadd_comm (sumNat m g2) (g1 m)]
      _ = sumNat m g1 +f (g1 m +f (sumNat m g2 +f g2 m)) := by rw [fadd_assoc (g1 m)]
      _ = (sumNat m g1 +f g1 m) +f (sumNat m g2 +f g2 m) := (fadd_assoc _ _ _).symm

theorem sumNat_mul_left (n : Nat) (c : F) (g : Nat → F) :
    c *f sumNat n g = sumNat n (fun k => c *f g k) := by
  induction n with
  | zero => simp [sumNat, fmul_zero]
  | succ m ih => simp only [sumNat, fleft_distrib, ih]

theorem sumNat_mul_right (n : Nat) (g : Nat → F) (c : F) :
    sumNat n g *f c = sumNat n (fun k => g k *f c) := by
  induction n with
  | zero => simp [sumNat, fzero_mul]
  | succ m ih => simp only [sumNat, fright_distrib, ih]

theorem sumNat_nonneg (n : Nat) (g : Nat → F) (h : ∀ k, k < n → fzero ≤f g k) :
    fzero ≤f sumNat n g := by
  induction n with
  | zero => exact fle_refl fzero
  | succ m ih =>
    exact fadd_nonneg (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

theorem sumNat_le_sumNat (n : Nat) (g1 g2 : Nat → F) (h : ∀ k, k < n → g1 k ≤f g2 k) :
    sumNat n g1 ≤f sumNat n g2 := by
  induction n with
  | zero => exact fle_refl fzero
  | succ m ih =>
    exact fadd_le_add (ih (fun k hk => h k (Nat.lt_succ_of_lt hk))) (h m (Nat.lt_succ_self m))

theorem fabs_sumNat_le (n : Nat) (g : Nat → F) :
    fabs (sumNat n g) ≤f sumNat n (fun k => fabs (g k)) := by
  induction n with
  | zero =>
    simp only [sumNat]
    rw [fabs_of_nonneg (fle_refl fzero)]
    exact fle_refl fzero
  | succ m ih =>
    simp only [sumNat]
    exact fle_trans (fabs_add_le _ _) (fadd_le_add_right ih _)

/-! ### Univariate Polynomial Growth & Vanishing Bounds -/

def polyEval (n : Nat) (c : Nat → F) (t : F) : F :=
  sumNat (n + 1) (fun k => c k *f fpow t k)

theorem poly_growth_bound (n d : Nat) (c : Nat → F) (C : F) (hC : fzero ≤f C)
    (hbound : ∀ t : F, fone ≤f t → polyEval n c t *f polyEval n c t ≤f C *f fpow t (2 * d)) :
    ∀ k : Nat, d < k → k ≤ n → c k = fzero := by
  induction n with
  | zero =>
    intro k hk hkn
    omega
  | succ m ih =>
    -- First show c (m + 1) = 0 if d < m + 1
    by_cases hdm : d < m + 1
    · have htop : c (m + 1) = fzero := by
        apply Classical.byContradiction
        intro hne
        have ha_pos : fzero <f fabs (c (m + 1)) := fabs_pos_of_ne_zero hne
        have ha2_pos : fzero <f c (m + 1) *f c (m + 1) := fsq_pos hne
        let B : F := sumNat (m + 1) (fun k => fabs (c k))
        have hB_nonneg : fzero ≤f B := sumNat_nonneg _ _ (fun k _ => fabs_nonneg (c k))
        have h2_pos : (fzero : F) <f fofNat 2 := fofNat_pos (by decide)
        have h4_pos : (fzero : F) <f fofNat 4 := fofNat_pos (by decide)
        let t1 : F := fone +f (fofNat 2 *f B) /f fabs (c (m + 1))
        let t2 : F := fone +f (fofNat 4 *f C) /f (c (m + 1) *f c (m + 1))
        let t : F := fmax t1 t2
        have ht1_ge1 : fone ≤f t1 := by
          have h := fadd_le_add_left (fdiv_nonneg (fmul_nonneg (fle_of_lt h2_pos) hB_nonneg) ha_pos) fone
          rw [fadd_zero] at h; exact h
        have ht_ge1 : fone ≤f t := fle_trans ht1_ge1 (fle_fmax_left t1 t2)
        have ht_pos : fzero <f t := flt_of_lt_of_le fzero_lt_one ht_ge1
        -- Bound lower terms: |sum_{k<=m} c k * t^k| <= B * t^m
        have hlow : fabs (sumNat (m + 1) (fun k => c k *f fpow t k)) ≤f B *f fpow t m := by
          calc fabs (sumNat (m + 1) (fun k => c k *f fpow t k))
              ≤f sumNat (m + 1) (fun k => fabs (c k *f fpow t k)) := fabs_sumNat_le _ _
            _ ≤f sumNat (m + 1) (fun k => fabs (c k) *f fpow t m) := by
                apply sumNat_le_sumNat
                intro k hk
                rw [fabs_mul_of_nonneg (fpow_nonneg (fle_of_lt ht_pos) k)]
                exact fmul_le_mul_of_nonneg_left (fpow_le_pow ht_ge1 (Nat.lt_succ_iff.mp hk)) (fabs_nonneg (c k))
            _ = B *f fpow t m := (sumNat_mul_right (m + 1) (fun k => fabs (c k)) (fpow t m)).symm
        -- Show 2 * B <= |c (m+1)| * t
        have h2B_le : fofNat 2 *f B ≤f fabs (c (m + 1)) *f t := by
          have ht1_le : (fofNat 2 *f B) /f fabs (c (m + 1)) ≤f t1 := by
            have h := fadd_le_add_right (fle_of_lt fzero_lt_one) ((fofNat 2 *f B) /f fabs (c (m + 1)))
            rw [fzero_add] at h; exact h
          have hle : (fofNat 2 *f B) /f fabs (c (m + 1)) ≤f t := fle_trans ht1_le (fle_fmax_left t1 t2)
          have hmul := (fdiv_le_iff ha_pos).mp hle
          rw [fmul_comm t (fabs (c (m + 1)))] at hmul
          exact hmul
        -- Therefore 2 * |low| <= |c (m+1)| * t^(m+1)
        have h2low : fofNat 2 *f fabs (sumNat (m + 1) (fun k => c k *f fpow t k))
            ≤f fabs (c (m + 1)) *f fpow t (m + 1) := by
          have htm_nn : fzero ≤f fpow t m := fpow_nonneg (fle_of_lt ht_pos) m
          calc fofNat 2 *f fabs (sumNat (m + 1) (fun k => c k *f fpow t k))
              ≤f fofNat 2 *f (B *f fpow t m) := fmul_le_mul_of_nonneg_left hlow (fle_of_lt h2_pos)
            _ = (fofNat 2 *f B) *f fpow t m := (fmul_assoc _ _ _).symm
            _ ≤f (fabs (c (m + 1)) *f t) *f fpow t m := fmul_le_mul_of_nonneg_right h2B_le htm_nn
            _ = fabs (c (m + 1)) *f fpow t (m + 1) := by
                simp only [fpow]; rw [fmul_assoc, fmul_comm t (fpow t m)]
        -- So 2 * |polyEval (m+1) c t| >= |c (m+1)| * t^(m+1)
        have hpoly_lb : fabs (c (m + 1)) *f fpow t (m + 1)
            ≤f fofNat 2 *f fabs (polyEval (m + 1) c t) := by
          have hrev : fabs (c (m + 1) *f fpow t (m + 1)) -f
              fabs (sumNat (m + 1) (fun k => c k *f fpow t k)) ≤f
              fabs (polyEval (m + 1) c t) := by
            have hpe : polyEval (m + 1) c t =
                c (m + 1) *f fpow t (m + 1) +f sumNat (m + 1) (fun k => c k *f fpow t k) := by
              show sumNat (m + 1) (fun k => c k *f fpow t k) +f c (m + 1) *f fpow t (m + 1) = _
              rw [fadd_comm]
            rw [hpe]
            exact fabs_sub_le _ _
          rw [fabs_mul_of_nonneg (fpow_nonneg (fle_of_lt ht_pos) (m + 1))] at hrev
          have hmul2 := fmul_le_mul_of_nonneg_left hrev (fle_of_lt h2_pos)
          rw [fmul_sub] at hmul2
          -- 2 * top - 2 * low >= top (since 2 * low <= top)
          have htop_le : fabs (c (m + 1)) *f fpow t (m + 1) ≤f
              fofNat 2 *f (fabs (c (m + 1)) *f fpow t (m + 1)) -f
              fofNat 2 *f fabs (sumNat (m + 1) (fun k => c k *f fpow t k)) := by
            apply fsub_nonneg_iff.mp
            have hid : ∀ X Y : F, (fofNat 2 *f X -f Y) -f X = X -f Y := fun X Y => by
              rw [fofNat_two, fright_distrib, fone_mul]
              unfold fsub
              rw [fadd_assoc, fadd_comm (-f Y) (-f X), ← fadd_assoc,
                  fadd_assoc X X (-f X), fadd_right_neg, fadd_zero]
            rw [hid]
            exact fsub_nonneg_iff.mpr h2low
          exact fle_trans htop_le hmul2
        -- Square both sides: c(m+1)^2 * t^(2*(m+1)) <= 4 * (polyEval (m+1) c t)^2
        have hsq_lb : (c (m + 1) *f c (m + 1)) *f fpow t (2 * (m + 1))
            ≤f fofNat 4 *f (polyEval (m + 1) c t *f polyEval (m + 1) c t) := by
          have hlhs_nn : fzero ≤f fabs (c (m + 1)) *f fpow t (m + 1) :=
            fmul_nonneg (fle_of_lt ha_pos) (fpow_nonneg (fle_of_lt ht_pos) (m + 1))
          have hrhs_nn : fzero ≤f fofNat 2 *f fabs (polyEval (m + 1) c t) :=
            fmul_nonneg (fle_of_lt h2_pos) (fabs_nonneg _)
          have hsq := fle_trans (fmul_le_mul_of_nonneg_right hpoly_lb hlhs_nn)
                                (fmul_le_mul_of_nonneg_left hpoly_lb hrhs_nn)
          have h22 : (fofNat 2 : F) *f fofNat 2 = fofNat 4 := by
            rw [fofNat_two, fleft_distrib, fmul_one]
            change (fone +f fone) +f (fone +f fone) =
                   (((fzero +f fone) +f fone) +f fone) +f fone
            rw [fzero_add, ← fadd_assoc]
          have hsq2 : ∀ u v : F, (u *f v) *f (u *f v) = (u *f u) *f (v *f v) := fun u v => by
            calc (u *f v) *f (u *f v)
                = u *f (v *f (u *f v)) := fmul_assoc _ _ _
              _ = u *f ((v *f u) *f v) := by rw [← fmul_assoc v u v]
              _ = u *f ((u *f v) *f v) := by rw [fmul_comm v u]
              _ = u *f (u *f (v *f v)) := by rw [fmul_assoc u v v]
              _ = (u *f u) *f (v *f v) := (fmul_assoc _ _ _).symm
          rw [hsq2, hsq2, fabs_sq, fabs_sq, h22, ← fpow_add] at hsq
          have hexp : (m + 1) + (m + 1) = 2 * (m + 1) := by omega
          rw [hexp] at hsq
          exact hsq
        -- Combine with hbound: c(m+1)^2 * t^(2*(m+1)) <= 4 * C * t^(2*d)
        have hcomb : (c (m + 1) *f c (m + 1)) *f fpow t (2 * (m + 1))
            ≤f (fofNat 4 *f C) *f fpow t (2 * d) := by
          have hb := fmul_le_mul_of_nonneg_left (hbound t ht_ge1) (fle_of_lt h4_pos)
          rw [← fmul_assoc (fofNat 4) C (fpow t (2 * d))] at hb
          exact fle_trans hsq_lb hb
        -- On the other hand, 4*C < c(m+1)^2 * t and 2*d + 1 <= 2*(m+1), so 4*C*t^(2*d) < c(m+1)^2 * t^(2*(m+1))!
        have h4C_lt : fofNat 4 *f C <f (c (m + 1) *f c (m + 1)) *f t := by
          have ht2_gt : (fofNat 4 *f C) /f (c (m + 1) *f c (m + 1)) <f t2 := by
            have h := fadd_lt_add_right fzero_lt_one ((fofNat 4 *f C) /f (c (m + 1) *f c (m + 1)))
            rw [fzero_add] at h; exact h
          have hlt := flt_of_lt_of_le ht2_gt (fle_fmax_right t1 t2)
          have hmul := fmul_lt_mul_of_pos_left hlt ha2_pos
          rw [fmul_div_cancel (flt_ne' ha2_pos)] at hmul
          exact hmul
        have hcontra : (fofNat 4 *f C) *f fpow t (2 * d)
            <f (c (m + 1) *f c (m + 1)) *f fpow t (2 * (m + 1)) := by
          have h1 := fmul_lt_mul_of_pos_right h4C_lt (fpow_pos ht_pos (2 * d))
          have h2 : ((c (m + 1) *f c (m + 1)) *f t) *f fpow t (2 * d)
              = (c (m + 1) *f c (m + 1)) *f fpow t (2 * d + 1) := by
            simp only [fpow]; rw [fmul_assoc, fmul_comm t (fpow t (2 * d))]
          have h3 : (c (m + 1) *f c (m + 1)) *f fpow t (2 * d + 1)
              ≤f (c (m + 1) *f c (m + 1)) *f fpow t (2 * (m + 1)) :=
            fmul_le_mul_of_nonneg_left (fpow_le_pow ht_ge1 (by omega)) (fle_of_lt ha2_pos)
          rw [h2] at h1
          exact flt_of_lt_of_le h1 h3
        exact fnot_le_of_lt hcontra hcomb
      -- Now apply IH to degree m
      intro k hk hkn
      by_cases hkm : k = m + 1
      · rw [hkm]; exact htop
      · apply ih
        · intro t ht
          have heq : polyEval (m + 1) c t = polyEval m c t := by
            unfold polyEval; simp only [sumNat, htop, fzero_mul, fadd_zero]
          rw [← heq]; exact hbound t ht
        · exact hk
        · omega
    · intro k hk hkn
      omega

theorem poly_zero_of_eval_zero (n : Nat) (c : Nat → F)
    (heval : ∀ t : F, polyEval n c t = fzero) :
    ∀ k : Nat, k ≤ n → c k = fzero := by
  have hpos : ∀ k : Nat, 0 < k → k ≤ n → c k = fzero := by
    apply poly_growth_bound n 0 c fzero (fle_refl fzero)
    intro t _
    rw [heval t, fzero_mul, fzero_mul]
    exact fle_refl fzero
  intro k hkn
  cases k with
  | zero =>
    have h0 := heval fzero
    have hsum : ∀ r : Nat, polyEval r c fzero = c 0 := by
      intro r
      unfold polyEval
      induction r with
      | zero => simp [sumNat, fpow, fmul_one, fzero_add]
      | succ m ihm =>
        simp only [sumNat, fpow, fmul_zero, fadd_zero]
        exact ihm
    rw [hsum n] at h0
    exact h0
  | succ j => exact hpos (j + 1) (Nat.zero_lt_succ j) hkn

theorem poly_vanish_bound (n m : Nat) (hmn : m ≤ n) (c : Nat → F) (C : F) (hC : fzero ≤f C)
    (hbound : ∀ t : F, fzero <f t → t ≤f fone → polyEval n c t *f polyEval n c t ≤f C *f fpow t (2 * m)) :
    ∀ k : Nat, k < m → c k = fzero := by
  -- Reverse polynomial: c_rev j = c (n - j). For s >= 1, t = 1/s in (0, 1],
  -- polyEval n c_rev s = s^n * polyEval n c (1/s), so (polyEval n c_rev s)^2 <= C * s^(2*(n-m)).
  let crev : Nat → F := fun j => c (n - j)
  have hrev_eval : ∀ s : F, fzero <f s →
      polyEval n crev s = fpow s n *f polyEval n c (finv s) := by
    intro s hs
    have hne : s ≠ fzero := flt_ne' hs
    have hinv_pow : ∀ a b : Nat, a + b = n → fpow s n *f fpow (finv s) a = fpow s b := by
      intro a b hab
      rw [← hab]
      have hcomm : a + b = b + a := Nat.add_comm a b
      rw [hcomm, fpow_add, fmul_assoc, ← fmul_pow, fmul_inv_cancel hne]
      have h1pow : ∀ r : Nat, fpow (fone : F) r = fone := by
        intro r; induction r with
        | zero => rfl
        | succ r' ihr => simp [fpow, ihr, fmul_one]
      rw [h1pow, fmul_one]
    -- Show sumNat (n+1) (fun j => c (n-j) * s^j) = sumNat (n+1) (fun k => c k * s^(n-k))
    have hrev_sum : ∀ r : Nat, ∀ g : Nat → F,
        sumNat (r + 1) (fun j => g (r - j)) = sumNat (r + 1) g := by
      intro r
      induction r with
      | zero => intro g; simp [sumNat]
      | succ r' ih =>
        intro g
        -- Split off the last term j = r'+1 (gives g 0) vs first term k = 0
        have hshift : ∀ q : Nat, ∀ h : Nat → F,
            sumNat (q + 1) h = h 0 +f sumNat q (fun i => h (i + 1)) := by
          intro q
          induction q with
          | zero => intro h; simp [sumNat, fzero_add, fadd_zero]
          | succ q' ihq =>
            intro h
            show sumNat (q' + 1) h +f h (q' + 1) = h 0 +f (sumNat q' (fun i => h (i + 1)) +f h (q' + 1))
            rw [ihq h, fadd_assoc]
        rw [sumNat, Nat.sub_self, hshift (r' + 1) g, fadd_comm (g 0)]
        congr 1
        have hcongr : sumNat (r' + 1) (fun j => g (r' + 1 - j)) =
            sumNat (r' + 1) (fun j => g ((r' - j) + 1)) := by
          apply sumNat_congr
          intro j hj
          have hsub : r' + 1 - j = (r' - j) + 1 := by omega
          rw [hsub]
        rw [hcongr]
        exact ih (fun i => g (i + 1))
    unfold polyEval
    rw [sumNat_mul_left]
    calc sumNat (n + 1) (fun j => c (n - j) *f fpow s j)
        = sumNat (n + 1) (fun j => c (n - j) *f fpow s (n - (n - j))) := by
            apply sumNat_congr
            intro j hj
            have heq : n - (n - j) = j := by omega
            rw [heq]
      _ = sumNat (n + 1) (fun k => c k *f fpow s (n - k)) :=
            hrev_sum n (fun k => c k *f fpow s (n - k))
      _ = sumNat (n + 1) (fun k => fpow s n *f (c k *f fpow (finv s) k)) := by
            apply sumNat_congr
            intro k hk
            rw [fmul_comm (fpow s n), fmul_assoc, fmul_comm (fpow (finv s) k) (fpow s n),
                hinv_pow k (n - k) (by omega)]
  have hrev_bound : ∀ s : F, fone ≤f s →
      polyEval n crev s *f polyEval n crev s ≤f C *f fpow s (2 * (n - m)) := by
    intro s hs
    have hs_pos : fzero <f s := flt_of_lt_of_le fzero_lt_one hs
    have hinv_pos : fzero <f finv s := finv_pos hs_pos
    have hinv_le1 : finv s ≤f fone := by
      have h := fmul_le_mul_of_nonneg_right hs (fle_of_lt hinv_pos)
      rw [fone_mul, fmul_inv_cancel (flt_ne' hs_pos)] at h
      exact h
    rw [hrev_eval s hs_pos]
    have hsq2 : ∀ u v : F, (u *f v) *f (u *f v) = (u *f u) *f (v *f v) := fun u v => by
      calc (u *f v) *f (u *f v)
          = u *f (v *f (u *f v)) := fmul_assoc _ _ _
        _ = u *f ((v *f u) *f v) := by rw [← fmul_assoc v u v]
        _ = u *f ((u *f v) *f v) := by rw [fmul_comm v u]
        _ = u *f (u *f (v *f v)) := by rw [fmul_assoc u v v]
        _ = (u *f u) *f (v *f v) := (fmul_assoc _ _ _).symm
    rw [hsq2, ← fpow_add]
    have hb := fmul_le_mul_of_nonneg_left (hbound (finv s) hinv_pos hinv_le1)
                 (fpow_nonneg (fle_of_lt hs_pos) (n + n))
    have hsimp : fpow s (n + n) *f (C *f fpow (finv s) (2 * m)) = C *f fpow s (2 * (n - m)) := by
      rw [fmul_comm (fpow s (n + n)), fmul_assoc, fmul_comm (fpow (finv s) (2 * m)) (fpow s (n + n))]
      have hsplit : n + n = 2 * (n - m) + 2 * m := by omega
      rw [hsplit, fpow_add, fmul_assoc, ← fmul_pow, fmul_inv_cancel (flt_ne' hs_pos)]
      have h1pow : ∀ r : Nat, fpow (fone : F) r = fone := by
        intro r; induction r with
        | zero => rfl
        | succ r' ihr => simp [fpow, ihr, fmul_one]
      rw [h1pow, fmul_one]
    rw [hsimp] at hb
    exact hb
  have hvan := poly_growth_bound n (n - m) crev C hC hrev_bound
  intro k hk
  have h := hvan (n - k) (by omega) (by omega)
  have heq : n - (n - k) = k := by omega
  change c (n - (n - k)) = fzero at h
  rw [heq] at h
  exact h

/-! ## Section 3: Example 3.2 Monomial Order, Gram Map, Varieties, and Cones -/

structure Exp3 where
  e0 : Nat
  e1 : Nat
  e2 : Nat
  deriving DecidableEq

def Exp3.deg (e : Exp3) : Nat := e.e0 + e.e1 + e.e2

def Exp3.add (a b : Exp3) : Exp3 := ⟨a.e0 + b.e0, a.e1 + b.e1, a.e2 + b.e2⟩

/-- The non-lexicographic monomial order from Example 3.2 of arXiv:2411.06468. -/
def ex32Lt (a b : Exp3) : Prop :=
  (a.e0 + a.e1 < b.e0 + b.e1) ∨
  (a.e0 + a.e1 = b.e0 + b.e1 ∧ a.e0 < b.e0) ∨
  (a.e0 = b.e0 ∧ a.e1 = b.e1 ∧ a.e2 < b.e2)

def ex32LtBool (a b : Exp3) : Bool :=
  (a.e0 + a.e1 < b.e0 + b.e1) ||
  ((a.e0 + a.e1 == b.e0 + b.e1) && (a.e0 < b.e0)) ||
  ((a.e0 == b.e0) && (a.e1 == b.e1) && (a.e2 < b.e2))

theorem ex32Lt_of_bool {a b : Exp3} (h : ex32LtBool a b = true) : ex32Lt a b := by
  unfold ex32LtBool at h
  unfold ex32Lt
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  rcases h with (h | ⟨h1, h2⟩) | ⟨⟨h1, h2⟩, h3⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl ⟨h1, h2⟩)
  · exact Or.inr (Or.inr ⟨h1, h2, h3⟩)

theorem ex32Lt_irrefl (a : Exp3) : ¬ ex32Lt a a := by
  intro h
  unfold ex32Lt at h
  omega

theorem ex32Lt_add {a b c d : Exp3} (h1 : ex32Lt a b) (h2 : ex32Lt c d) :
    ex32Lt (a.add c) (b.add d) := by
  unfold ex32Lt Exp3.add at *
  simp only [] at *
  omega

/-- The 21 exponents of I_{3,5} ordered from greatest to least under ex32Lt. -/
def alpha (i : Fin 21) : Exp3 :=
  match i.val with
  | 0  => ⟨5, 0, 0⟩
  | 1  => ⟨4, 1, 0⟩
  | 2  => ⟨3, 2, 0⟩
  | 3  => ⟨2, 3, 0⟩
  | 4  => ⟨1, 4, 0⟩
  | 5  => ⟨0, 5, 0⟩
  | 6  => ⟨4, 0, 1⟩
  | 7  => ⟨3, 1, 1⟩
  | 8  => ⟨2, 2, 1⟩
  | 9  => ⟨1, 3, 1⟩
  | 10 => ⟨0, 4, 1⟩
  | 11 => ⟨3, 0, 2⟩
  | 12 => ⟨2, 1, 2⟩
  | 13 => ⟨1, 2, 2⟩
  | 14 => ⟨0, 3, 2⟩
  | 15 => ⟨2, 0, 3⟩
  | 16 => ⟨1, 1, 3⟩
  | 17 => ⟨0, 2, 3⟩
  | 18 => ⟨1, 0, 4⟩
  | 19 => ⟨0, 1, 4⟩
  | _  => ⟨0, 0, 5⟩

private theorem checkAlphaDeg :
    (List.finRange 21).all (fun i => (alpha i).deg == 5) = true := by decide

theorem alpha_deg (i : Fin 21) : (alpha i).deg = 5 := by
  have h := checkAlphaDeg
  rw [List.all_eq_true] at h
  have hi := h i (List.mem_finRange i)
  exact beq_iff_eq.mp hi

private def checkAlphaStrictDec : Bool :=
  (List.finRange 21).all fun i =>
    (List.finRange 21).all fun j =>
      !(i.val < j.val) || ex32LtBool (alpha j) (alpha i)

private theorem checkAlphaStrictDec_eq : checkAlphaStrictDec = true := by decide

theorem alpha_strict_dec {i j : Fin 21} (h : i.val < j.val) : ex32Lt (alpha j) (alpha i) := by
  have hall := checkAlphaStrictDec_eq
  unfold checkAlphaStrictDec at hall
  rw [List.all_eq_true] at hall
  have hi := hall i (List.mem_finRange i)
  rw [List.all_eq_true] at hi
  have hij := hi j (List.mem_finRange j)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hij
  rcases hij with hnot | hlt
  · exact False.elim (hnot h)
  · exact ex32Lt_of_bool hlt

theorem alpha_pair_ne_double {s t j : Fin 21} (hs : s.val < j.val) (ht : t.val < j.val) :
    (alpha s).add (alpha t) ≠ (alpha j).add (alpha j) := by
  intro heq
  have hlt := ex32Lt_add (alpha_strict_dec hs) (alpha_strict_dec ht)
  rw [heq] at hlt
  exact ex32Lt_irrefl _ hlt

theorem alpha_inj {i j : Fin 21} (h : alpha i = alpha j) : i = j := by
  by_cases hlt : i.val < j.val
  · have := alpha_strict_dec hlt; rw [h] at this; exact False.elim (ex32Lt_irrefl _ this)
  · by_cases hgt : j.val < i.val
    · have := alpha_strict_dec hgt; rw [h] at this; exact False.elim (ex32Lt_irrefl _ this)
    · exact Fin.ext (by omega)

/-! ### List Sums and Ternary Forms -/

def listSum : List F → F
  | [] => fzero
  | a :: as => a +f listSum as

theorem listSum_nil : listSum ([] : List F) = fzero := rfl
theorem listSum_cons (a : F) (as : List F) : listSum (a :: as) = a +f listSum as := rfl

theorem listSum_append (l1 l2 : List F) : listSum (l1 ++ l2) = listSum l1 +f listSum l2 := by
  induction l1 with
  | nil => simp [listSum, fzero_add]
  | cons a as ih => simp only [List.cons_append, listSum, ih, fadd_assoc]

theorem listSum_map_zero {α : Type} (l : List α) :
    listSum (l.map fun _ => (fzero : F)) = fzero := by
  induction l with
  | nil => rfl
  | cons _ as ih => simp [listSum, ih, fzero_add]

theorem listSum_map_congr {α : Type} {l : List α} {g1 g2 : α → F}
    (h : ∀ a ∈ l, g1 a = g2 a) : listSum (l.map g1) = listSum (l.map g2) := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    simp only [List.map, listSum]
    rw [h a (List.mem_cons_self ..), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

theorem listSum_map_add {α : Type} (l : List α) (g1 g2 : α → F) :
    listSum (l.map fun a => g1 a +f g2 a) = listSum (l.map g1) +f listSum (l.map g2) := by
  induction l with
  | nil => simp [listSum, fzero_add]
  | cons a as ih =>
    simp only [List.map, listSum, ih]
    calc (g1 a +f g2 a) +f (listSum (as.map g1) +f listSum (as.map g2))
        = g1 a +f (g2 a +f (listSum (as.map g1) +f listSum (as.map g2))) := fadd_assoc _ _ _
      _ = g1 a +f ((g2 a +f listSum (as.map g1)) +f listSum (as.map g2)) := by rw [← fadd_assoc (g2 a)]
      _ = g1 a +f ((listSum (as.map g1) +f g2 a) +f listSum (as.map g2)) := by rw [fadd_comm (g2 a)]
      _ = g1 a +f (listSum (as.map g1) +f (g2 a +f listSum (as.map g2))) := by rw [fadd_assoc (listSum (as.map g1))]
      _ = (g1 a +f listSum (as.map g1)) +f (g2 a +f listSum (as.map g2)) := (fadd_assoc _ _ _).symm

theorem listSum_map_mul_left {α : Type} (l : List α) (c : F) (g : α → F) :
    c *f listSum (l.map g) = listSum (l.map fun a => c *f g a) := by
  induction l with
  | nil => simp [listSum, fmul_zero]
  | cons a as ih => simp only [List.map, listSum, fleft_distrib, ih]

theorem listSum_map_mul_right {α : Type} (l : List α) (g : α → F) (c : F) :
    listSum (l.map g) *f c = listSum (l.map fun a => g a *f c) := by
  induction l with
  | nil => simp [listSum, fzero_mul]
  | cons a as ih => simp only [List.map, listSum, fright_distrib, ih]

theorem listSum_map_swap {α β : Type} (l1 : List α) (l2 : List β) (g : α → β → F) :
    listSum (l1.map fun a => listSum (l2.map fun b => g a b)) =
    listSum (l2.map fun b => listSum (l1.map fun a => g a b)) := by
  induction l1 with
  | nil => simp [listSum, listSum_map_zero]
  | cons a as ih =>
    simp only [List.map, listSum, ih, ← listSum_map_add]

theorem listSum_nonneg (l : List F) (h : ∀ a ∈ l, fzero ≤f a) : fzero ≤f listSum l := by
  induction l with
  | nil => exact fle_refl fzero
  | cons a as ih =>
    exact fadd_nonneg (h a (List.mem_cons_self ..)) (ih fun b hb => h b (List.mem_cons_of_mem a hb))

theorem listSum_le_mem {l : List F} (hnn : ∀ a ∈ l, fzero ≤f a) {x : F} (hx : x ∈ l) :
    x ≤f listSum l := by
  induction l with
  | nil => cases hx
  | cons a as ih =>
    simp only [listSum]
    rcases List.mem_cons.mp hx with rfl | hmem
    · have hrest := listSum_nonneg as (fun b hb => hnn b (List.mem_cons_of_mem x hb))
      have h := fadd_le_add_left hrest x
      rw [fadd_zero] at h; exact h
    · have ha := hnn a (List.mem_cons_self ..)
      have hrest := ih (fun b hb => hnn b (List.mem_cons_of_mem a hb)) hmem
      have h := fadd_le_add ha hrest
      rw [fzero_add] at h; exact h

theorem listSum_ite_eq {α : Type} [DecidableEq α] (l : List α) (hnodup : l.Nodup)
    (e : α) (he : e ∈ l) (v : F) :
    listSum (l.map fun a => if e = a then v else fzero) = v := by
  induction l with
  | nil => cases he
  | cons a as ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.map, listSum]
    rcases List.mem_cons.mp he with rfl | hmem
    · simp only [↓reduceIte]
      have hrest : listSum (as.map fun b => if e = b then v else fzero) = fzero := by
        calc listSum (as.map fun b => if e = b then v else fzero)
            = listSum (as.map fun _ => (fzero : F)) := by
                apply listSum_map_congr
                intro b hb
                have hne : e ≠ b := fun h => hnodup.1 (h ▸ hb)
                simp [hne]
          _ = fzero := listSum_map_zero as
      rw [hrest, fadd_zero]
    · have hne : e ≠ a := fun h => hnodup.1 (h ▸ hmem)
      simp only [hne, ↓reduceIte, fzero_add]
      exact ih hnodup.2 hmem

/-- Evaluation of a monomial X^e at x = (x0, x1, x2). -/
def evalExp (e : Exp3) (x : F × F × F) : F :=
  fpow x.1 e.e0 *f (fpow x.2.1 e.e1 *f fpow x.2.2 e.e2)

theorem evalExp_add (a b : Exp3) (x : F × F × F) :
    evalExp (a.add b) x = evalExp a x *f evalExp b x := by
  unfold evalExp Exp3.add
  rw [fpow_add, fpow_add, fpow_add]
  have h4 : ∀ p q r s : F, (p *f q) *f (r *f s) = (p *f r) *f (q *f s) := fun p q r s => by
    calc (p *f q) *f (r *f s)
        = p *f (q *f (r *f s)) := fmul_assoc _ _ _
      _ = p *f ((q *f r) *f s) := by rw [← fmul_assoc q r s]
      _ = p *f ((r *f q) *f s) := by rw [fmul_comm q r]
      _ = p *f (r *f (q *f s)) := by rw [fmul_assoc r q s]
      _ = (p *f r) *f (q *f s) := (fmul_assoc _ _ _).symm
  rw [h4 (fpow x.2.1 a.e1) (fpow x.2.1 b.e1) (fpow x.2.2 a.e2) (fpow x.2.2 b.e2)]
  exact h4 _ _ _ _

/-- Canonical duplicate-free list of all Exp3 of total degree D. -/
def expsOfDeg (D : Nat) : List Exp3 :=
  (List.range (D + 1)).flatMap fun e0 =>
    (List.range (D + 1 - e0)).map fun e1 =>
      ⟨e0, e1, D - e0 - e1⟩

theorem mem_expsOfDeg {D : Nat} {e : Exp3} : e ∈ expsOfDeg D ↔ e.deg = D := by
  unfold expsOfDeg Exp3.deg
  simp only [List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨e0, he0, e1, he1, rfl⟩
    simp only []
    omega
  · intro hdeg
    refine ⟨e.e0, by omega, e.e1, by omega, ?_⟩
    cases e with
    | mk a b c =>
      simp only [] at hdeg ⊢
      congr 1; omega

private theorem nodup_flatMap_helper {α β : Type} (l : List α) (f : α → List β)
    (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a ∈ l, ∀ b ∈ l, a ≠ b → ∀ x, x ∈ f a → x ∉ f b) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨hf a (List.mem_cons_self ..), ?_, ?_⟩
    · apply ih hl.2 (fun b hb => hf b (List.mem_cons_of_mem a hb))
      intro b hb c hc hbc x hxb
      exact hdisj b (List.mem_cons_of_mem a hb) c (List.mem_cons_of_mem a hc) hbc x hxb
    · intro x hxa y hyb heq
      subst heq
      rw [List.mem_flatMap] at hyb
      rcases hyb with ⟨b, hb, hxb⟩
      have hab : a ≠ b := fun h => hl.1 (h ▸ hb)
      exact hdisj a (List.mem_cons_self ..) b (List.mem_cons_of_mem a hb) hab x hxa hxb

private theorem nodup_map_of_inj {α β : Type} {f : α → β} (hinj : ∀ a b, f a = f b → a = b)
    {l : List α} (hl : l.Nodup) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a as ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hl.2⟩
    intro hmem
    rw [List.mem_map] at hmem
    rcases hmem with ⟨b, hb, hfb⟩
    exact hl.1 (hinj b a hfb ▸ hb)

theorem nodup_expsOfDeg (D : Nat) : (expsOfDeg D).Nodup := by
  unfold expsOfDeg
  apply nodup_flatMap_helper (List.range (D + 1)) _ List.nodup_range
  · intro e0 _
    apply nodup_map_of_inj
    · intro a b hab; injection hab
    · exact List.nodup_range
  · intro a _ b _ hne x hxa hxb
    simp only [List.mem_map] at hxa hxb
    rcases hxa with ⟨_, _, rfl⟩
    rcases hxb with ⟨_, _, h2⟩
    injection h2 with h0
    exact hne h0.symm

/-- Evaluation of a homogeneous ternary form of degree D represented by `f : Exp3 → F`. -/
def evalForm (D : Nat) (f : Exp3 → F) (x : F × F × F) : F :=
  listSum ((expsOfDeg D).map fun e => f e *f evalExp e x)

theorem evalForm_as_nested_poly (D : Nat) (f : Exp3 → F) (x0 x1 : F) :
    evalForm D f (x0, x1, fone) =
    polyEval D (fun e0 => polyEval (D - e0) (fun e1 => f ⟨e0, e1, D - e0 - e1⟩) x1) x0 := by
  have h1pow : ∀ r : Nat, fpow (fone : F) r = fone := by
    intro r; induction r with
    | zero => rfl
    | succ r' ihr => simp [fpow, ihr, fmul_one]
  have hsum_range : ∀ n : Nat, ∀ g : Nat → F,
      listSum ((List.range n).map g) = sumNat n g := by
    intro n
    induction n with
    | zero => intro g; rfl
    | succ m ih =>
      intro g
      rw [List.range_succ, List.map_append, listSum_append, ih, List.map, List.map, listSum_cons, listSum_nil, fadd_zero]
      rfl
  have hflat : ∀ l : List Nat, ∀ g : Nat → List Exp3, ∀ h : Exp3 → F,
      listSum ((l.flatMap g).map h) = listSum (l.map fun a => listSum ((g a).map h)) := by
    intro l g h
    induction l with
    | nil => rfl
    | cons a as ih =>
      simp only [List.flatMap_cons, List.map_append, listSum_append, List.map, listSum, ih]
  unfold evalForm expsOfDeg polyEval
  rw [hflat, hsum_range]
  apply sumNat_congr
  intro e0 he0
  rw [List.map_map, hsum_range]
  have hsub : D + 1 - e0 = (D - e0) + 1 := by omega
  rw [hsub, sumNat_mul_right]
  apply sumNat_congr
  intro e1 _
  simp only [Function.comp, evalExp, h1pow, fmul_one]
  rw [fmul_assoc, fmul_comm (fpow x0 e0) (fpow x1 e1), ← fmul_assoc]

/-- 3-variable homogeneous polynomial identity theorem over any ordered field F. -/
theorem form_zero_of_eval_zero (D : Nat) (f : Exp3 → F)
    (heval : ∀ x : F × F × F, evalForm D f x = fzero) :
    ∀ e : Exp3, e.deg = D → f e = fzero := by
  intro e hdeg
  have houter : ∀ x1 : F, ∀ k : Nat, k ≤ D →
      polyEval (D - k) (fun e1 => f ⟨k, e1, D - k - e1⟩) x1 = fzero := by
    intro x1
    apply poly_zero_of_eval_zero D
    intro x0
    rw [← evalForm_as_nested_poly D f x0 x1]
    exact heval (x0, x1, fone)
  have hinner : ∀ j : Nat, j ≤ D - e.e0 → f ⟨e.e0, j, D - e.e0 - j⟩ = fzero := by
    apply poly_zero_of_eval_zero (D - e.e0)
    intro x1
    exact houter x1 e.e0 (by unfold Exp3.deg at hdeg; omega)
  have heq : f ⟨e.e0, e.e1, D - e.e0 - e.e1⟩ = f e := by
    congr 1; cases e; unfold Exp3.deg at hdeg; simp only [] at hdeg ⊢; congr 1; omega
  rw [← heq]
  exact hinner e.e1 (by unfold Exp3.deg at hdeg; omega)

/-! ### Gram Map, Quadratic Forms, Varieties V_i, and Cones C_i -/

structure Sym21 (F : Type) where
  entry : Fin 21 → Fin 21 → F
  symm : ∀ i j : Fin 21, entry i j = entry j i

def sumFin21 (g : Fin 21 → F) : F :=
  listSum ((List.finRange 21).map g)

theorem sumFin21_congr {g1 g2 : Fin 21 → F} (h : ∀ i : Fin 21, g1 i = g2 i) :
    sumFin21 g1 = sumFin21 g2 :=
  listSum_map_congr (fun i _ => h i)

theorem sumFin21_add (g1 g2 : Fin 21 → F) :
    sumFin21 (fun i => g1 i +f g2 i) = sumFin21 g1 +f sumFin21 g2 :=
  listSum_map_add _ g1 g2

theorem sumFin21_mul_left (c : F) (g : Fin 21 → F) :
    c *f sumFin21 g = sumFin21 (fun i => c *f g i) :=
  listSum_map_mul_left _ c g

theorem sumFin21_mul_right (g : Fin 21 → F) (c : F) :
    sumFin21 g *f c = sumFin21 (fun i => g i *f c) :=
  listSum_map_mul_right _ g c

theorem sumFin21_swap (g : Fin 21 → Fin 21 → F) :
    sumFin21 (fun i => sumFin21 (fun j => g i j)) =
    sumFin21 (fun j => sumFin21 (fun i => g i j)) :=
  listSum_map_swap _ _ g

theorem sumFin21_zero : sumFin21 (fun _ => (fzero : F)) = fzero :=
  listSum_map_zero _

theorem sumFin21_ite_eq (k : Fin 21) (v : F) :
    sumFin21 (fun i => if k = i then v else fzero) = v :=
  listSum_ite_eq (List.finRange 21) (List.nodup_finRange 21) k (List.mem_finRange k) v

def dot21 (u v : Fin 21 → F) : F :=
  sumFin21 (fun i => u i *f v i)

def quadForm (A : Sym21 F) (z : Fin 21 → F) : F :=
  sumFin21 (fun i => sumFin21 (fun j => A.entry i j *f (z i *f z j)))

def monomVec (x : F × F × F) : Fin 21 → F :=
  fun i => evalExp (alpha i) x

/-- The Gram map G : Sym_21(F) -> F_{3,10}(F). -/
def gramMap (A : Sym21 F) : Exp3 → F :=
  fun e => sumFin21 fun s => sumFin21 fun t =>
    if (alpha s).add (alpha t) = e then A.entry s t else fzero

theorem evalForm_gramMap (A : Sym21 F) (x : F × F × F) :
    evalForm 10 (gramMap A) x = quadForm A (monomVec x) := by
  unfold evalForm gramMap quadForm monomVec
  calc listSum ((expsOfDeg 10).map fun e =>
          (sumFin21 fun s => sumFin21 fun t =>
            if (alpha s).add (alpha t) = e then A.entry s t else fzero) *f evalExp e x)
      = listSum ((expsOfDeg 10).map fun e =>
          sumFin21 fun s => sumFin21 fun t =>
            (if (alpha s).add (alpha t) = e then A.entry s t else fzero) *f evalExp e x) := by
          apply listSum_map_congr; intro e _
          rw [sumFin21_mul_right]
          apply sumFin21_congr; intro s
          rw [sumFin21_mul_right]
    _ = sumFin21 fun s => listSum ((expsOfDeg 10).map fun e =>
          sumFin21 fun t =>
            (if (alpha s).add (alpha t) = e then A.entry s t else fzero) *f evalExp e x) := by
          exact listSum_map_swap _ _ _
    _ = sumFin21 fun s => sumFin21 fun t =>
          listSum ((expsOfDeg 10).map fun e =>
            (if (alpha s).add (alpha t) = e then A.entry s t else fzero) *f evalExp e x) := by
          apply sumFin21_congr; intro s
          exact listSum_map_swap _ _ _
    _ = sumFin21 fun s => sumFin21 fun t =>
          A.entry s t *f (evalExp (alpha s) x *f evalExp (alpha t) x) := by
          apply sumFin21_congr; intro s
          apply sumFin21_congr; intro t
          have hmem : (alpha s).add (alpha t) ∈ expsOfDeg 10 := by
            rw [mem_expsOfDeg]
            unfold Exp3.deg Exp3.add
            have hs := alpha_deg s; have ht := alpha_deg t
            unfold Exp3.deg at hs ht
            simp only []
            omega
          calc listSum ((expsOfDeg 10).map fun e =>
                  (if (alpha s).add (alpha t) = e then A.entry s t else fzero) *f evalExp e x)
              = listSum ((expsOfDeg 10).map fun e =>
                  if (alpha s).add (alpha t) = e then A.entry s t *f evalExp ((alpha s).add (alpha t)) x else fzero) := by
                  apply listSum_map_congr; intro e _
                  by_cases he : (alpha s).add (alpha t) = e
                  · rw [if_pos he, if_pos he, he]
                  · rw [if_neg he, if_neg he, fzero_mul]
            _ = A.entry s t *f evalExp ((alpha s).add (alpha t)) x :=
                  listSum_ite_eq (expsOfDeg 10) (nodup_expsOfDeg 10) _ hmem _
            _ = A.entry s t *f (evalExp (alpha s) x *f evalExp (alpha t) x) := by
                  rw [evalExp_add]

/-- The sets T_r from Example 3.2 (constraining coordinates 0..r to m_0(x)..m_r(x)). -/
def inT (r : Nat) (z : Fin 21 → F) : Prop :=
  ∃ x : F × F × F, ∀ k : Fin 21, k.val ≤ r → z k = evalExp (alpha k) x

/-- The index map from H_i (i in 0..18) to T_{hIdx i} in Example 3.2:
    H_0 = T_0, H_1 = T_2, H_2 = T_3, H_3 = T_4, H_4 = T_5, H_i = T_{i+2} for i = 5..18. -/
def hIdx (i : Fin 19) : Nat :=
  match i.val with
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 4
  | 4 => 5
  | k => k + 2

def inH (i : Fin 19) (z : Fin 21 → F) : Prop := inT (hIdx i) z

/-- Homogeneous polynomial in 21 variables over F (list of (coeff, exponent-tuple) pairs). -/
structure HomPoly21 (F : Type) where
  deg : Nat
  terms : List (F × (Fin 21 → Nat))
  hom : ∀ p ∈ terms, (List.finRange 21).foldl (fun acc k => acc + p.2 k) 0 = deg

def evalMonom21 (e : Fin 21 → Nat) (z : Fin 21 → F) : F :=
  (List.finRange 21).foldl (fun acc k => acc *f fpow (z k) (e k)) fone

def evalHomPoly21 (P : HomPoly21 F) (z : Fin 21 → F) : F :=
  listSum (P.terms.map fun p => p.1 *f evalMonom21 p.2 z)

/-- Real points of the Zariski closure V_i = ZariskiClosure(H_i) in P^20. -/
def inV (i : Fin 19) (z : Fin 21 → F) : Prop :=
  ∀ P : HomPoly21 F, (∀ w : Fin 21 → F, inH i w → evalHomPoly21 P w = fzero) →
    evalHomPoly21 P z = fzero

theorem inV_of_inH {i : Fin 19} {z : Fin 21 → F} (hz : inH i z) : inV i z :=
  fun P hP => hP z hz

/-- The separating cone C_i = C_{V_i} in F_{3,10}(F) for i = 0..18. -/
def inCone (i : Fin 19) (f : Exp3 → F) : Prop :=
  ∃ A : Sym21 F, gramMap A = f ∧ ∀ z : Fin 21 → F, inV i z → fzero ≤f quadForm A z

private theorem checkHIdxMono :
    (List.finRange 19).all (fun i => (List.finRange 19).all (fun j => !(i.val ≤ j.val) || (hIdx i ≤ hIdx j))) = true := by
  decide

theorem hIdx_mono {i j : Fin 19} (h : i.val ≤ j.val) : hIdx i ≤ hIdx j := by
  have hall := checkHIdxMono
  rw [List.all_eq_true] at hall
  have hi := hall i (List.mem_finRange i)
  rw [List.all_eq_true] at hi
  have hij := hi j (List.mem_finRange j)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq] at hij
  rcases hij with hnot | hle
  · exact False.elim (hnot h)
  · exact hle

theorem inCone_mono {i j : Fin 19} (h : i.val ≤ j.val) {f : Exp3 → F} (hf : inCone i f) :
    inCone j f := by
  rcases hf with ⟨A, hA, hpsd⟩
  refine ⟨A, hA, fun z hz => hpsd z ?_⟩
  intro P hP
  apply hz P
  intro w hw
  apply hP w
  rcases hw with ⟨x, hx⟩
  exact ⟨x, fun k hk => hx k (Nat.le_trans hk (hIdx_mono h))⟩

/-! ## Section 4: Coordinate-by-Coordinate Completion of the Square (LDL^T / Schur Complement) -/

/-- A symmetric matrix A is supported on indices < bound. -/
def supportedBelow (bound : Nat) (A : Sym21 F) : Prop :=
  ∀ s t : Fin 21, bound ≤ s.val ∨ bound ≤ t.val → A.entry s t = fzero

/-- Linear independence of m_0, ..., m_{j-1} over F. -/
theorem linear_indep_alpha {j : Nat} (c : Fin 21 → F)
    (hsupp : ∀ k : Fin 21, j ≤ k.val → c k = fzero)
    (heval : ∀ x : F × F × F, sumFin21 (fun k => c k *f evalExp (alpha k) x) = fzero) :
    ∀ k : Fin 21, c k = fzero := by
  -- Define a degree-5 form f(e) = c k if e = alpha k else 0
  let f : Exp3 → F := fun e => sumFin21 (fun k => if alpha k = e then c k else fzero)
  have hfeval : ∀ x : F × F × F, evalForm 5 f x = fzero := by
    intro x
    have heq : evalForm 5 f x = sumFin21 (fun k => c k *f evalExp (alpha k) x) := by
      unfold evalForm
      calc listSum ((expsOfDeg 5).map fun e =>
              (sumFin21 fun k => if alpha k = e then c k else fzero) *f evalExp e x)
          = listSum ((expsOfDeg 5).map fun e =>
              sumFin21 fun k => (if alpha k = e then c k else fzero) *f evalExp e x) := by
              apply listSum_map_congr; intro e _; rw [sumFin21_mul_right]
        _ = sumFin21 fun k => listSum ((expsOfDeg 5).map fun e =>
              (if alpha k = e then c k else fzero) *f evalExp e x) := listSum_map_swap _ _ _
        _ = sumFin21 fun k => c k *f evalExp (alpha k) x := by
              apply sumFin21_congr; intro k
              have hmem : alpha k ∈ expsOfDeg 5 := mem_expsOfDeg.mpr (alpha_deg k)
              calc listSum ((expsOfDeg 5).map fun e =>
                      (if alpha k = e then c k else fzero) *f evalExp e x)
                  = listSum ((expsOfDeg 5).map fun e =>
                      if alpha k = e then c k *f evalExp (alpha k) x else fzero) := by
                      apply listSum_map_congr; intro e _
                      by_cases h : alpha k = e
                      · rw [if_pos h, if_pos h, h]
                      · rw [if_neg h, if_neg h, fzero_mul]
                _ = c k *f evalExp (alpha k) x :=
                      listSum_ite_eq (expsOfDeg 5) (nodup_expsOfDeg 5) _ hmem _
    rw [heq]; exact heval x
  have hfzero := form_zero_of_eval_zero 5 f hfeval
  intro k
  have hk := hfzero (alpha k) (alpha_deg k)
  have hck : f (alpha k) = c k := by
    show sumFin21 (fun i => if alpha i = alpha k then c i else fzero) = c k
    calc sumFin21 (fun i => if alpha i = alpha k then c i else fzero)
        = sumFin21 (fun i => if k = i then c k else fzero) := by
            apply sumFin21_congr; intro i
            by_cases h : k = i
            · rw [if_pos h, if_pos (congrArg alpha h.symm), h]
            · rw [if_neg h, if_neg (fun heq => h (alpha_inj heq).symm)]
      _ = c k := sumFin21_ite_eq k (c k)
  rw [← hck]; exact hk

/-- Single-step elimination of coordinate `p` (where `j <= p.val`) from a PSD quadratic form
    supported on indices `<= p.val`. -/
private theorem elim_one_coord (j : Nat) (p : Fin 21) (hjp : j ≤ p.val) (M : Sym21 F)
    (hsupp : supportedBelow (p.val + 1) M)
    (hpsd : ∀ x : F × F × F, ∀ z : Fin 21 → F,
      (∀ k : Fin 21, k.val < j → z k = evalExp (alpha k) x) → fzero ≤f quadForm M z) :
    ∃ (terms : List (F × (Fin 21 → F))) (M' : Sym21 F),
      (∀ t ∈ terms, fzero <f t.1) ∧
      supportedBelow p.val M' ∧
      (∀ z : Fin 21 → F,
        quadForm M z = listSum (terms.map fun t => t.1 *f (dot21 t.2 z *f dot21 t.2 z)) +f quadForm M' z) ∧
      (∀ x : F × F × F, ∀ z : Fin 21 → F,
        (∀ k : Fin 21, k.val < j → z k = evalExp (alpha k) x) → fzero ≤f quadForm M' z) := by
  -- Helper: evaluate quadForm M at basis vector e_p gives M.entry p p >= 0
  have hdiag_nn : fzero ≤f M.entry p p := by
    let ep : Fin 21 → F := fun k => if p = k then fone else fzero
    have hep : ∀ k : Fin 21, k.val < j → ep k = evalExp (alpha k) (fzero, fzero, fzero) := by
      intro k hk
      have hne : p ≠ k := fun h => by subst h; omega
      simp only [ep, if_neg hne]
      -- evalExp (alpha k) (0,0,0) = 0 since deg(alpha k) = 5 > 0
      have hdeg := alpha_deg k
      unfold Exp3.deg at hdeg
      unfold evalExp
      cases h0 : (alpha k).e0 with
      | succ n0 => simp [fpow, fmul_zero, fzero_mul]
      | zero =>
        cases h1 : (alpha k).e1 with
        | succ n1 => simp [fpow, fmul_zero, fzero_mul]
        | zero =>
          cases h2 : (alpha k).e2 with
          | succ n2 => simp [fpow, fmul_zero]
          | zero => omega
    have hq := hpsd (fzero, fzero, fzero) ep hep
    have hq_eq : quadForm M ep = M.entry p p := by
      unfold quadForm
      calc sumFin21 (fun s => sumFin21 (fun t => M.entry s t *f (ep s *f ep t)))
          = sumFin21 (fun s => if p = s then sumFin21 (fun t => M.entry p t *f (fone *f ep t)) else fzero) := by
              apply sumFin21_congr; intro s
              by_cases hs : p = s
              · rw [if_pos hs, ← hs]; simp [ep]
              · rw [if_neg hs]
                calc sumFin21 (fun t => M.entry s t *f (ep s *f ep t))
                    = sumFin21 (fun _ => (fzero : F)) := by
                        apply sumFin21_congr; intro t
                        simp only [ep, if_neg hs, fzero_mul, fmul_zero]
                  _ = fzero := sumFin21_zero
        _ = sumFin21 (fun t => M.entry p t *f (fone *f ep t)) := sumFin21_ite_eq p _
        _ = sumFin21 (fun t => if p = t then M.entry p p else fzero) := by
              apply sumFin21_congr; intro t
              by_cases ht : p = t
              · rw [if_pos ht, ← ht]; simp [ep, fone_mul, fmul_one]
              · rw [if_neg ht]; simp [ep, if_neg ht, fmul_zero]
        _ = M.entry p p := sumFin21_ite_eq p _
    rw [hq_eq] at hq
    exact hq
  -- Split into M_{p,p} > 0 vs M_{p,p} = 0
  rcases hdiag_nn with hd_pos | hd_zero
  · -- Case 1: d = M_{p,p} > 0. Complete the square in z_p!
    let d : F := M.entry p p
    let v : Fin 21 → F := fun s => M.entry s p /f d
    let M' : Sym21 F :=
      { entry := fun s t => M.entry s t -f d *f (v s *f v t)
        symm := fun s t => by rw [M.symm s t, fmul_comm (v s) (v t)] }
    refine ⟨[(d, v)], M', ?_, ?_, ?_, ?_⟩
    · intro t ht
      simp only [List.mem_singleton] at ht
      rw [ht]; exact hd_pos
    · -- M' is supported below p.val
      intro s t hst
      by_cases hbig : p.val + 1 ≤ s.val ∨ p.val + 1 ≤ t.val
      · have hMst : M.entry s t = fzero := hsupp s t hbig
        have hv0 : v s *f v t = fzero := by
          rcases hbig with hs | ht
          · have hsp : M.entry s p = fzero := hsupp s p (Or.inl hs)
            simp only [v, hsp, fdiv, fzero_mul]
          · have htp : M.entry t p = fzero := hsupp t p (Or.inl ht)
            simp only [v, htp, fdiv, fzero_mul, fmul_zero]
        simp only [M', hMst, hv0, fmul_zero, fsub_zero]
      · -- Either s = p or t = p
        have hsp_or_tp : s = p ∨ t = p := by
          rcases hst with hs | ht
          · left; exact Fin.ext (by omega)
          · right; exact Fin.ext (by omega)
        have hd_ne : d ≠ fzero := flt_ne' hd_pos
        have hvp : v p = fone := by
          show M.entry p p /f d = fone
          exact fmul_inv_cancel hd_ne
        rcases hsp_or_tp with hsp | htp
        · subst hsp
          show M.entry s t -f d *f (v s *f v t) = fzero
          rw [hvp, fone_mul, M.symm s t]
          show M.entry t s -f d *f (M.entry t s /f d) = fzero
          rw [fmul_div_cancel hd_ne, fsub_self]
        · subst htp
          show M.entry s t -f d *f (v s *f v t) = fzero
          rw [hvp, fmul_one]
          show M.entry s t -f d *f (M.entry s t /f d) = fzero
          rw [fmul_div_cancel hd_ne, fsub_self]
    · -- Algebraic identity: quadForm M z = d * (v . z)^2 + quadForm M' z
      intro z
      simp only [List.map, listSum, fadd_zero]
      have hdot_sq : d *f (dot21 v z *f dot21 v z) =
          sumFin21 (fun s => sumFin21 (fun t => (d *f (v s *f v t)) *f (z s *f z t))) := by
        unfold dot21
        rw [sumFin21_mul_right, sumFin21_mul_left]
        apply sumFin21_congr; intro s
        rw [sumFin21_mul_left, sumFin21_mul_left]
        apply sumFin21_congr; intro t
        -- d * ((v s * z s) * (v t * z t)) = (d * (v s * v t)) * (z s * z t)
        have h4 : (v s *f z s) *f (v t *f z t) = (v s *f v t) *f (z s *f z t) := by
          calc (v s *f z s) *f (v t *f z t)
              = v s *f (z s *f (v t *f z t)) := fmul_assoc _ _ _
            _ = v s *f ((z s *f v t) *f z t) := by rw [← fmul_assoc (z s) (v t) (z t)]
            _ = v s *f ((v t *f z s) *f z t) := by rw [fmul_comm (z s) (v t)]
            _ = v s *f (v t *f (z s *f z t)) := by rw [fmul_assoc (v t) (z s) (z t)]
            _ = (v s *f v t) *f (z s *f z t) := (fmul_assoc _ _ _).symm
        rw [h4, ← fmul_assoc]
      rw [hdot_sq]
      unfold quadForm
      rw [← sumFin21_add]
      apply sumFin21_congr; intro s
      rw [← sumFin21_add]
      apply sumFin21_congr; intro t
      show M.entry s t *f (z s *f z t) =
        d *f (v s *f v t) *f (z s *f z t) +f (M.entry s t -f d *f (v s *f v t)) *f (z s *f z t)
      rw [← fright_distrib, fadd_comm, fsub_add_cancel]
    · -- Nonnegativity of M' on the same domain: choose z_p so that v . z = 0!
      intro x z hz
      have hd_ne : d ≠ fzero := flt_ne' hd_pos
      have hvp : v p = fone := fmul_inv_cancel hd_ne
      let zp_val : F := -f sumFin21 (fun s => if p = s then fzero else v s *f z s)
      let z' : Fin 21 → F := fun s => if p = s then zp_val else z s
      have hz' : ∀ k : Fin 21, k.val < j → z' k = evalExp (alpha k) x := by
        intro k hk
        have hne : p ≠ k := fun h => by subst h; omega
        simp only [z', if_neg hne]
        exact hz k hk
      have hdot0 : dot21 v z' = fzero := by
        unfold dot21
        have hsplit : sumFin21 (fun s => v s *f z' s) =
            sumFin21 (fun s => (if p = s then zp_val else fzero) +f
                               (if p = s then fzero else v s *f z s)) := by
          apply sumFin21_congr; intro s
          by_cases hs : p = s
          · rw [if_pos hs, if_pos hs, fadd_zero, ← hs]
            simp only [z', if_pos rfl, hvp, fone_mul]
          · rw [if_neg hs, if_neg hs, fzero_add]
            simp only [z', if_neg hs]
        rw [hsplit, sumFin21_add, sumFin21_ite_eq p zp_val]
        exact fadd_left_neg _
      -- Since M' is supported below p.val, quadForm M' z' = quadForm M' z!
      have hM'eq : quadForm M' z' = quadForm M' z := by
        unfold quadForm
        apply sumFin21_congr; intro s
        apply sumFin21_congr; intro t
        by_cases hst : p = s ∨ p = t
        · have h0 : M'.entry s t = fzero := by
            -- reuse supportedBelow proof: s = p or t = p
            rcases hst with rfl | rfl
            · show M.entry p t -f d *f (v p *f v t) = fzero
              rw [hvp, fone_mul, M.symm p t]; exact (fmul_div_cancel hd_ne ▸ fsub_self (M.entry t p))
            · show M.entry s p -f d *f (v s *f v p) = fzero
              rw [hvp, fmul_one]; exact (fmul_div_cancel hd_ne ▸ fsub_self (M.entry s p))
          rw [h0, fzero_mul, fzero_mul]
        · have hns : p ≠ s := fun h => hst (Or.inl h)
          have hnt : p ≠ t := fun h => hst (Or.inr h)
          simp only [z', if_neg hns, if_neg hnt]
      have hMz' := hpsd x z' hz'
      have hdecomp : quadForm M z' = d *f (dot21 v z' *f dot21 v z') +f quadForm M' z' := by
        -- Same identity as above
        have hdot_sq : d *f (dot21 v z' *f dot21 v z') =
            sumFin21 (fun s => sumFin21 (fun t => (d *f (v s *f v t)) *f (z' s *f z' t))) := by
          unfold dot21
          rw [sumFin21_mul_right, sumFin21_mul_left]
          apply sumFin21_congr; intro s
          rw [sumFin21_mul_left, sumFin21_mul_left]
          apply sumFin21_congr; intro t
          have h4 : (v s *f z' s) *f (v t *f z' t) = (v s *f v t) *f (z' s *f z' t) := by
            calc (v s *f z' s) *f (v t *f z' t)
                = v s *f (z' s *f (v t *f z' t)) := fmul_assoc _ _ _
              _ = v s *f ((z' s *f v t) *f z' t) := by rw [← fmul_assoc (z' s) (v t) (z' t)]
              _ = v s *f ((v t *f z' s) *f z' t) := by rw [fmul_comm (z' s) (v t)]
              _ = v s *f (v t *f (z' s *f z' t)) := by rw [fmul_assoc (v t) (z' s) (z' t)]
              _ = (v s *f v t) *f (z' s *f z' t) := (fmul_assoc _ _ _).symm
          rw [h4, ← fmul_assoc]
        rw [hdot_sq]; unfold quadForm; rw [← sumFin21_add]
        apply sumFin21_congr; intro s; rw [← sumFin21_add]
        apply sumFin21_congr; intro t
        show M.entry s t *f (z' s *f z' t) =
          d *f (v s *f v t) *f (z' s *f z' t) +f (M.entry s t -f d *f (v s *f v t)) *f (z' s *f z' t)
        rw [← fright_distrib, fadd_comm, fsub_add_cancel]
      rw [hdecomp, hdot0, fzero_mul, fmul_zero, fzero_add, hM'eq] at hMz'
      exact hMz'
  · -- Case 2: M_{p,p} = 0. Then the entire p-th row and column of M vanish!
    have hd0 : M.entry p p = fzero := hd_zero.symm
    -- For any z satisfying the constraint on < j, linear term L(z) = sum_{s != p} M_{s,p} z_s = 0
    have hlin_zero : ∀ x : F × F × F, ∀ z : Fin 21 → F,
        (∀ k : Fin 21, k.val < j → z k = evalExp (alpha k) x) →
        sumFin21 (fun s => if p = s then fzero else M.entry s p *f z s) = fzero := by
      intro x z hz
      let L : F := sumFin21 (fun s => if p = s then fzero else M.entry s p *f z s)
      let z0 : Fin 21 → F := fun s => if p = s then fzero else z s
      let Q0 : F := quadForm M z0
      -- For any t : F, setting z_t(p) = t and z_t(s) = z s gives Q(z_t) = Q0 + 2 * t * L >= 0
      have hquad_t : ∀ t : F, fzero ≤f Q0 +f (fofNat 2 *f t) *f L := by
        intro t
        let zt : Fin 21 → F := fun s => if p = s then t else z s
        have hzt : ∀ k : Fin 21, k.val < j → zt k = evalExp (alpha k) x := by
          intro k hk
          have hne : p ≠ k := fun h => by subst h; omega
          simp only [zt, if_neg hne]; exact hz k hk
        have hq := hpsd x zt hzt
        have hq_exp : quadForm M zt = Q0 +f (fofNat 2 *f t) *f L := by
          -- Split each sum into (s = p) + (s != p)
          have hsplit_sum : ∀ g : Fin 21 → F,
              sumFin21 g = g p +f sumFin21 (fun s => if p = s then fzero else g s) := by
            intro g
            calc sumFin21 g
                = sumFin21 (fun s => (if p = s then g p else fzero) +f
                                     (if p = s then fzero else g s)) := by
                    apply sumFin21_congr; intro s
                    by_cases hs : p = s
                    · rw [if_pos hs, if_pos hs, fadd_zero, ← hs]
                    · rw [if_neg hs, if_neg hs, fzero_add]
              _ = g p +f sumFin21 (fun s => if p = s then fzero else g s) := by
                    rw [sumFin21_add, sumFin21_ite_eq p (g p)]
          have hrow_p : sumFin21 (fun s => M.entry p s *f (zt p *f zt s)) = t *f L := by
            rw [hsplit_sum]
            simp only [zt, ↓reduceIte, hd0, fzero_mul, fzero_add]
            unfold L
            rw [sumFin21_mul_left]
            apply sumFin21_congr; intro s
            by_cases hs : p = s
            · simp [hs, fmul_zero]
            · simp only [hs, ↓reduceIte, M.symm p s]
              rw [fmul_comm t (M.entry s p *f z s), fmul_assoc, fmul_comm (z s) t, ← fmul_assoc]
          have hcol_p : sumFin21 (fun s => if p = s then fzero else M.entry s p *f (zt s *f zt p)) = t *f L := by
            unfold L
            rw [sumFin21_mul_left]
            apply sumFin21_congr; intro s
            by_cases hs : p = s
            · simp [hs, fmul_zero]
            · simp only [hs, ↓reduceIte, zt]
              rw [fmul_comm t (M.entry s p *f z s), fmul_assoc]
          have hQ0_eq : Q0 = sumFin21 (fun s => if p = s then fzero else
              sumFin21 (fun u => if p = u then fzero else M.entry s u *f (z s *f z u))) := by
            unfold Q0 quadForm
            rw [hsplit_sum]
            have hp0 : sumFin21 (fun u => M.entry p u *f (z0 p *f z0 u)) = fzero := by
              calc sumFin21 (fun u => M.entry p u *f (z0 p *f z0 u))
                  = sumFin21 (fun _ => (fzero : F)) := by
                      apply sumFin21_congr; intro u; simp [z0, fzero_mul, fmul_zero]
                _ = fzero := sumFin21_zero
            rw [hp0, fzero_add]
            apply sumFin21_congr; intro s
            by_cases hs : p = s
            · simp [hs]
            · simp only [hs, ↓reduceIte]
              rw [hsplit_sum]
              simp only [z0, ↓reduceIte, fmul_zero, fzero_add]
              apply sumFin21_congr; intro u
              by_cases hu : p = u
              · simp [hu]
              · simp [hs, hu]
          unfold quadForm
          rw [hsplit_sum, hrow_p]
          have hrest : sumFin21 (fun s => if p = s then fzero else
              sumFin21 (fun u => M.entry s u *f (zt s *f zt u))) = t *f L +f Q0 := by
            calc sumFin21 (fun s => if p = s then fzero else
                    sumFin21 (fun u => M.entry s u *f (zt s *f zt u)))
                = sumFin21 (fun s =>
                    (if p = s then fzero else M.entry s p *f (zt s *f zt p)) +f
                    (if p = s then fzero else sumFin21 (fun u => if p = u then fzero else M.entry s u *f (z s *f z u)))) := by
                    apply sumFin21_congr; intro s
                    by_cases hs : p = s
                    · simp [hs, fzero_add]
                    · simp only [hs, ↓reduceIte]
                      rw [hsplit_sum]
                      congr 1
                      apply sumFin21_congr; intro u
                      by_cases hu : p = u
                      · simp [hu]
                      · simp [zt, hs, hu]
              _ = t *f L +f Q0 := by rw [sumFin21_add, hcol_p, ← hQ0_eq]
          rw [hrest, ← fadd_assoc, fadd_comm (t *f L +f t *f L) Q0]
          congr 1
          rw [fofNat_two, fright_distrib, fone_mul, fright_distrib]
        rw [hq_exp] at hq
        exact hq
      -- If L != 0, pick t = -(Q0 + 1) / (2 * L), giving Q0 + 2*t*L = -1 < 0!
      apply Classical.byContradiction
      intro hLne
      have h2ne : (fofNat 2 : F) ≠ fzero := flt_ne' (fofNat_pos (by decide))
      have h2Lne : fofNat 2 *f L ≠ fzero := fun h => by
        rcases fmul_eq_zero_iff.mp h with h2 | hL
        · exact h2ne h2
        · exact hLne hL
      let t : F := (-f (Q0 +f fone)) /f (fofNat 2 *f L)
      have hle := hquad_t t
      have hval : Q0 +f (fofNat 2 *f t) *f L = -f fone := by
        have hmul : (fofNat 2 *f t) *f L = -f (Q0 +f fone) := by
          calc (fofNat 2 *f t) *f L
              = t *f (fofNat 2 *f L) := by rw [fmul_comm (fofNat 2) t, fmul_assoc]
            _ = -f (Q0 +f fone) := fdiv_mul_cancel h2Lne
        rw [hmul, fneg_add, ← fadd_assoc, fadd_right_neg, fzero_add]
      rw [hval] at hle
      have hneg1 : -f (fone : F) <f fzero := by
        have h := fneg_lt_neg (fzero_lt_one (F := F))
        rw [fneg_zero] at h; exact h
      exact fnot_le_of_lt hneg1 hle
    -- Deduce M.entry s p = 0 for all s!
    have hcol_zero : ∀ s : Fin 21, M.entry s p = fzero := by
      -- First for s with j <= s.val (using x = 0 and basis vector e_s)
      have hge_zero : ∀ s : Fin 21, j ≤ s.val → M.entry s p = fzero := by
        intro s hs
        by_cases hsp : p = s
        · rw [← hsp]; exact hd0
        · let es : Fin 21 → F := fun k => if s = k then fone else fzero
          have hes : ∀ k : Fin 21, k.val < j → es k = evalExp (alpha k) (fzero, fzero, fzero) := by
            intro k hk
            have hne : s ≠ k := fun h => by subst h; omega
            simp only [es, if_neg hne]
            have hdeg := alpha_deg k
            unfold Exp3.deg at hdeg
            unfold evalExp
            cases h0 : (alpha k).e0 with
            | succ _ => simp [fpow, fmul_zero, fzero_mul]
            | zero =>
              cases h1 : (alpha k).e1 with
              | succ _ => simp [fpow, fmul_zero, fzero_mul]
              | zero =>
                cases h2 : (alpha k).e2 with
                | succ _ => simp [fpow, fmul_zero]
                | zero => omega
          have hl := hlin_zero (fzero, fzero, fzero) es hes
          have hl_eq : sumFin21 (fun k => if p = k then fzero else M.entry k p *f es k) = M.entry s p := by
            calc sumFin21 (fun k => if p = k then fzero else M.entry k p *f es k)
                = sumFin21 (fun k => if s = k then M.entry s p else fzero) := by
                    apply sumFin21_congr; intro k
                    by_cases hk : s = k
                    · rw [if_pos hk, ← hk, if_neg hsp]; simp [es, fmul_one]
                    · rw [if_neg hk]; by_cases hpk : p = k
                      · rw [if_pos hpk]
                      · rw [if_neg hpk]; simp [es, if_neg hk, fmul_zero]
              _ = M.entry s p := sumFin21_ite_eq s _
          rw [hl_eq] at hl; exact hl
      -- Now for s < j, use linear_indep_alpha!
      apply linear_indep_alpha (j := j) (fun s => M.entry s p) hge_zero
      intro x
      let zx : Fin 21 → F := fun k => if k.val < j then evalExp (alpha k) x else fzero
      have hzx : ∀ k : Fin 21, k.val < j → zx k = evalExp (alpha k) x := by
        intro k hk; simp [zx, hk]
      have hl := hlin_zero x zx hzx
      have heq : sumFin21 (fun s => M.entry s p *f evalExp (alpha s) x) =
          sumFin21 (fun s => if p = s then fzero else M.entry s p *f zx s) := by
        apply sumFin21_congr; intro s
        by_cases hs : s.val < j
        · have hne : p ≠ s := fun h => by subst h; omega
          rw [if_neg hne]; simp [zx, hs]
        · have h0 : M.entry s p = fzero := hge_zero s (by omega)
          rw [h0, fzero_mul]
          by_cases hps : p = s
          · rw [if_pos hps]
          · rw [if_neg hps, fzero_mul]
      rw [heq]; exact hl
    -- M itself is already supported below p.val!
    refine ⟨[], M, ?_, ?_, ?_, hpsd⟩
    · intro _ ht; cases ht
    · intro s t hst
      by_cases hbig : p.val + 1 ≤ s.val ∨ p.val + 1 ≤ t.val
      · exact hsupp s t hbig
      · rcases hst with hs | ht
        · have hsp : s = p := Fin.ext (by omega)
          rw [hsp, M.symm]; exact hcol_zero t
        · have htp : t = p := Fin.ext (by omega)
          rw [htp]; exact hcol_zero s
    · intro z; simp [listSum, fzero_add]

/-- Full coordinate-by-coordinate LDL^T / Schur-complement elimination of all free coordinates
    `j, j+1, ..., 20`. -/
theorem ldl_eliminate (j : Nat) (hj : j ≤ 21) (A : Sym21 F)
    (hpsd : ∀ x : F × F × F, ∀ z : Fin 21 → F,
      (∀ k : Fin 21, k.val < j → z k = evalExp (alpha k) x) → fzero ≤f quadForm A z) :
    ∃ (terms : List (F × (Fin 21 → F))) (G : Sym21 F),
      (∀ t ∈ terms, fzero <f t.1) ∧
      supportedBelow j G ∧
      (∀ z : Fin 21 → F,
        quadForm A z = listSum (terms.map fun t => t.1 *f (dot21 t.2 z *f dot21 t.2 z)) +f quadForm G z) ∧
      (∀ x : F × F × F, fzero ≤f quadForm G (monomVec x)) := by
  -- Induct on `bound` from 21 down to j via `d = bound - j`
  have hgen : ∀ d : Nat, j + d ≤ 21 → ∀ M : Sym21 F,
      supportedBelow (j + d) M →
      (∀ x : F × F × F, ∀ z : Fin 21 → F,
        (∀ k : Fin 21, k.val < j → z k = evalExp (alpha k) x) → fzero ≤f quadForm M z) →
      ∃ (terms : List (F × (Fin 21 → F))) (G : Sym21 F),
        (∀ t ∈ terms, fzero <f t.1) ∧
        supportedBelow j G ∧
        (∀ z : Fin 21 → F,
          quadForm M z = listSum (terms.map fun t => t.1 *f (dot21 t.2 z *f dot21 t.2 z)) +f quadForm G z) ∧
        (∀ x : F × F × F, fzero ≤f quadForm G (monomVec x)) := by
    intro d
    induction d with
    | zero =>
      intro _ M hsupp hMpsd
      refine ⟨[], M, ?_, hsupp, ?_, ?_⟩
      · intro _ h; cases h
      · intro z; simp [listSum, fzero_add]
      · intro x; exact hMpsd x (monomVec x) (fun _ _ => rfl)
    | succ d' ih =>
      intro hle M hsupp hMpsd
      let p : Fin 21 := ⟨j + d', by omega⟩
      have hjp : j ≤ p.val := Nat.le_add_right j d'
      have hsupp' : supportedBelow (p.val + 1) M := hsupp
      obtain ⟨terms1, M1, hpos1, hsupp1, hid1, hpsd1⟩ := elim_one_coord j p hjp M hsupp' hMpsd
      obtain ⟨terms2, G, hpos2, hsuppG, hid2, hpsdG⟩ := ih (by omega) M1 hsupp1 hpsd1
      refine ⟨terms1 ++ terms2, G, ?_, hsuppG, ?_, hpsdG⟩
      · intro t ht
        rcases List.mem_append.mp ht with h1 | h2
        · exact hpos1 t h1
        · exact hpos2 t h2
      · intro z
        rw [hid1 z, hid2 z, List.map_append, listSum_append, fadd_assoc]
  apply hgen (21 - j) (by omega) A
  · intro s t hst; omega
  · exact hpsd

/-! ## Section 5: Motzkin SOS-Domination Vanishing Lemma -/

def motzkinEval (x : F × F × F) : F :=
  evalExp ⟨4, 2, 0⟩ x +f evalExp ⟨2, 4, 0⟩ x +f evalExp ⟨0, 0, 6⟩ x -f
    fofNat 3 *f evalExp ⟨2, 2, 2⟩ x

private theorem fpow_one_base (n : Nat) : fpow (fone : F) n = fone := by
  induction n with
  | zero => rfl
  | succ k ih => simp [fpow, ih, fmul_one]

private theorem fpow_neg_one_even (n : Nat) : fpow (-f (fone : F)) (2 * n) = fone := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have hexp : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [hexp, fpow_add, ih, fone_mul, fpow_two, fneg_mul_neg, fone_mul]

private theorem fpow_neg_one_odd (n : Nat) : fpow (-f (fone : F)) (2 * n + 1) = -f fone := by
  rw [fpow_add, fpow_neg_one_even, fone_mul]
  simp [fpow, fone_mul]

/-- Helper: sum over List.range n equals sumNat n. -/
private theorem listSum_range_eq_sumNat (n : Nat) (g : Nat → F) :
    listSum ((List.range n).map g) = sumNat n g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [List.range_succ, List.map_append, listSum_append, ih, List.map, List.map,
        listSum_cons, listSum_nil, fadd_zero]
    rfl

private theorem expsOfDeg3_eq :
    expsOfDeg 3 = [⟨0, 0, 3⟩, ⟨0, 1, 2⟩, ⟨0, 2, 1⟩, ⟨0, 3, 0⟩,
                   ⟨1, 0, 2⟩, ⟨1, 1, 1⟩, ⟨1, 2, 0⟩,
                   ⟨2, 0, 1⟩, ⟨2, 1, 0⟩, ⟨3, 0, 0⟩] := rfl

/-- Helper: if a ternary cubic p satisfies p(x)^2 <= C * M(x) on nonzero x,
    then the three monomials (3,0,0), (2,0,1), (1,0,2) vanish. -/
private theorem motzkin_kill_x0_corner (p : Exp3 → F) (C : F) (hC : fzero ≤f C)
    (hbound : ∀ x : F × F × F, x.1 ≠ fzero → x.2.1 ≠ fzero → x.2.2 ≠ fzero →
      evalForm 3 p x *f evalForm 3 p x ≤f C *f motzkinEval x) :
    p ⟨3, 0, 0⟩ = fzero ∧ p ⟨2, 0, 1⟩ = fzero ∧ p ⟨1, 0, 2⟩ = fzero := by
  let c : Nat → F := fun k =>
    listSum ((expsOfDeg 3).map fun e => if 3 * e.e0 + 2 * e.e2 = k then p e else fzero)
  have hpeval : ∀ t : F, evalForm 3 p (fpow t 3, fone, fpow t 2) = polyEval 9 c t := by
    intro t
    unfold polyEval
    rw [← listSum_range_eq_sumNat 10]
    unfold c evalForm
    calc listSum ((expsOfDeg 3).map fun e => p e *f evalExp e (fpow t 3, fone, fpow t 2))
        = listSum ((expsOfDeg 3).map fun e =>
            listSum ((List.range 10).map fun k =>
              (if 3 * e.e0 + 2 * e.e2 = k then p e else fzero) *f fpow t k)) := by
            apply listSum_map_congr; intro e he
            have hdeg : e.deg = 3 := mem_expsOfDeg.mp he
            have hlt : 3 * e.e0 + 2 * e.e2 ∈ List.range 10 := by
              rw [List.mem_range]; unfold Exp3.deg at hdeg; omega
            have heval : evalExp e (fpow t 3, fone, fpow t 2) = fpow t (3 * e.e0 + 2 * e.e2) := by
              unfold evalExp
              rw [fpow_one_base, fone_mul, ← fpow_mul, ← fpow_mul, ← fpow_add]
            rw [heval]
            symm
            calc listSum ((List.range 10).map fun k =>
                    (if 3 * e.e0 + 2 * e.e2 = k then p e else fzero) *f fpow t k)
                = listSum ((List.range 10).map fun k =>
                    if 3 * e.e0 + 2 * e.e2 = k then p e *f fpow t (3 * e.e0 + 2 * e.e2) else fzero) := by
                    apply listSum_map_congr; intro k _
                    by_cases hk : 3 * e.e0 + 2 * e.e2 = k
                    · simp [hk]
                    · simp [hk, fzero_mul]
              _ = p e *f fpow t (3 * e.e0 + 2 * e.e2) :=
                    listSum_ite_eq (List.range 10) List.nodup_range _ hlt _
      _ = listSum ((List.range 10).map fun k =>
            listSum ((expsOfDeg 3).map fun e =>
              (if 3 * e.e0 + 2 * e.e2 = k then p e else fzero) *f fpow t k)) :=
            listSum_map_swap _ _ _
      _ = listSum ((List.range 10).map fun k =>
            listSum ((expsOfDeg 3).map fun e =>
              if 3 * e.e0 + 2 * e.e2 = k then p e else fzero) *f fpow t k) := by
            apply listSum_map_congr; intro k _
            rw [listSum_map_mul_right]
  have hmotz_ub : ∀ t : F, fone ≤f t →
      motzkinEval (fpow t 3, fone, fpow t 2) ≤f fofNat 3 *f fpow t 12 := by
    intro t ht
    have ht_pos : fzero <f t := flt_of_lt_of_le fzero_lt_one ht
    have he : ∀ a b d : Nat,
        evalExp ⟨a, b, d⟩ (fpow t 3, fone, fpow t 2) = fpow t (3 * a + 2 * d) := by
      intro a b d; unfold evalExp; rw [fpow_one_base, fone_mul, ← fpow_mul, ← fpow_mul, ← fpow_add]
    unfold motzkinEval
    rw [he 4 2 0, he 2 4 0, he 0 0 6, he 2 2 2]
    have h12 : fpow t 6 ≤f fpow t 12 := fpow_le_pow ht (by decide)
    have h3t10 : fzero ≤f fofNat 3 *f fpow t 10 :=
      fmul_nonneg (fofNat_nonneg 3) (fpow_nonneg (fle_of_lt ht_pos) 10)
    have hsum : fpow t 12 +f fpow t 6 +f fpow t 12 ≤f fofNat 3 *f fpow t 12 := by
      rw [fofNat_three, fright_distrib, fright_distrib, fone_mul]
      exact fadd_le_add_right (fadd_le_add_left h12 (fpow t 12)) (fpow t 12)
    have hsub_le : (fpow t 12 +f fpow t 6 +f fpow t 12) -f fofNat 3 *f fpow t 10 ≤f
        fpow t 12 +f fpow t 6 +f fpow t 12 := by
      apply fsub_nonneg_iff.mp
      have hid : (fpow t 12 +f fpow t 6 +f fpow t 12) -f
          ((fpow t 12 +f fpow t 6 +f fpow t 12) -f fofNat 3 *f fpow t 10) =
          fofNat 3 *f fpow t 10 := by
        unfold fsub
        rw [fneg_add, fneg_neg, ← fadd_assoc, fadd_right_neg, fzero_add]
      rw [hid]; exact h3t10
    exact fle_trans hsub_le hsum
  have hgrowth := poly_growth_bound 9 6 c (C *f fofNat 3) (fmul_nonneg hC (fofNat_nonneg 3)) (by
    intro t ht
    have ht_pos : fzero <f t := flt_of_lt_of_le fzero_lt_one ht
    have ht3_ne : fpow t 3 ≠ fzero := flt_ne' (fpow_pos ht_pos 3)
    have ht2_ne : fpow t 2 ≠ fzero := flt_ne' (fpow_pos ht_pos 2)
    have h1_ne : (fone : F) ≠ fzero := OrderedField.zero_ne_one.symm
    rw [← hpeval t]
    have hb := hbound (fpow t 3, fone, fpow t 2) ht3_ne h1_ne ht2_ne
    have hm := fmul_le_mul_of_nonneg_left (hmotz_ub t ht) hC
    rw [← fmul_assoc] at hm
    exact fle_trans hb hm)
  have hc9 : c 9 = p ⟨3, 0, 0⟩ := by
    simp [c, expsOfDeg3_eq, listSum, fzero_add, fadd_zero]
  have hc8 : c 8 = p ⟨2, 0, 1⟩ := by
    simp [c, expsOfDeg3_eq, listSum, fzero_add, fadd_zero]
  have hc7 : c 7 = p ⟨1, 0, 2⟩ := by
    simp [c, expsOfDeg3_eq, listSum, fzero_add, fadd_zero]
  exact ⟨hc9 ▸ hgrowth 9 (by decide) (by decide),
         hc8 ▸ hgrowth 8 (by decide) (by decide),
         hc7 ▸ hgrowth 7 (by decide) (by decide)⟩

/-- If a ternary cubic p satisfies p(x)^2 <= C * M(x) for all x with nonzero coordinates,
    then p is identically zero. -/
theorem motzkin_sos_dom_vanish (p : Exp3 → F) (C : F) (hC : fzero ≤f C)
    (hbound : ∀ x : F × F × F, x.1 ≠ fzero → x.2.1 ≠ fzero → x.2.2 ≠ fzero →
      evalForm 3 p x *f evalForm 3 p x ≤f C *f motzkinEval x) :
    ∀ e : Exp3, e.deg = 3 → p e = fzero := by
  -- Kill (3,0,0), (2,0,1), (1,0,2)
  have ⟨h300, h201, h102⟩ := motzkin_kill_x0_corner p C hC hbound
  -- Kill (0,3,0), (0,2,1), (0,1,2) by swapping x0 <-> x1
  let pSwap : Exp3 → F := fun e => p ⟨e.e1, e.e0, e.e2⟩
  have hswap_eval : ∀ x : F × F × F, evalForm 3 pSwap x = evalForm 3 p (x.2.1, x.1, x.2.2) := by
    intro x
    have hsw : ∀ a b d : Nat, evalExp ⟨a, b, d⟩ x = evalExp ⟨b, a, d⟩ (x.2.1, x.1, x.2.2) := by
      intro a b d; unfold evalExp
      rw [← fmul_assoc, fmul_comm (fpow x.1 a) (fpow x.2.1 b), fmul_assoc]
    -- Both sides sum the exact same 10 terms
    have hbij : ∀ e : Exp3, e ∈ expsOfDeg 3 → (⟨e.e1, e.e0, e.e2⟩ : Exp3) ∈ expsOfDeg 3 := by
      intro e he; rw [mem_expsOfDeg] at he ⊢; unfold Exp3.deg at he ⊢; simp only []; omega
    unfold evalForm pSwap
    calc listSum ((expsOfDeg 3).map fun e => p ⟨e.e1, e.e0, e.e2⟩ *f evalExp e x)
        = listSum ((expsOfDeg 3).map fun e =>
            listSum ((expsOfDeg 3).map fun e' =>
              if (⟨e.e1, e.e0, e.e2⟩ : Exp3) = e' then p e' *f evalExp e' (x.2.1, x.1, x.2.2) else fzero)) := by
            apply listSum_map_congr; intro e he
            symm
            calc listSum ((expsOfDeg 3).map fun e' =>
                    if (⟨e.e1, e.e0, e.e2⟩ : Exp3) = e' then p e' *f evalExp e' (x.2.1, x.1, x.2.2) else fzero)
                = listSum ((expsOfDeg 3).map fun e' =>
                    if (⟨e.e1, e.e0, e.e2⟩ : Exp3) = e' then p ⟨e.e1, e.e0, e.e2⟩ *f evalExp ⟨e.e1, e.e0, e.e2⟩ (x.2.1, x.1, x.2.2) else fzero) := by
                    apply listSum_map_congr; intro e' _
                    by_cases h : (⟨e.e1, e.e0, e.e2⟩ : Exp3) = e'
                    · simp [h]
                    · simp [h]
              _ = p ⟨e.e1, e.e0, e.e2⟩ *f evalExp ⟨e.e1, e.e0, e.e2⟩ (x.2.1, x.1, x.2.2) :=
                    listSum_ite_eq (expsOfDeg 3) (nodup_expsOfDeg 3) _ (hbij e he) _
              _ = p ⟨e.e1, e.e0, e.e2⟩ *f evalExp e x := by rw [← hsw e.e0 e.e1 e.e2]
      _ = listSum ((expsOfDeg 3).map fun e' =>
            listSum ((expsOfDeg 3).map fun e =>
              if (⟨e.e1, e.e0, e.e2⟩ : Exp3) = e' then p e' *f evalExp e' (x.2.1, x.1, x.2.2) else fzero)) :=
            listSum_map_swap _ _ _
      _ = listSum ((expsOfDeg 3).map fun e' => p e' *f evalExp e' (x.2.1, x.1, x.2.2)) := by
            apply listSum_map_congr; intro e' he'
            calc listSum ((expsOfDeg 3).map fun e =>
                    if (⟨e.e1, e.e0, e.e2⟩ : Exp3) = e' then p e' *f evalExp e' (x.2.1, x.1, x.2.2) else fzero)
                = listSum ((expsOfDeg 3).map fun e =>
                    if (⟨e'.e1, e'.e0, e'.e2⟩ : Exp3) = e then p e' *f evalExp e' (x.2.1, x.1, x.2.2) else fzero) := by
                    apply listSum_map_congr; intro e _
                    have hiff : (⟨e.e1, e.e0, e.e2⟩ : Exp3) = e' ↔ (⟨e'.e1, e'.e0, e'.e2⟩ : Exp3) = e := by
                      cases e; cases e'; simp; constructor <;> (rintro ⟨h1, h2, h3⟩; exact ⟨h2.symm, h1.symm, h3.symm⟩)
                    by_cases h : (⟨e'.e1, e'.e0, e'.e2⟩ : Exp3) = e
                    · simp [h, hiff.mpr h]
                    · simp [h, mt hiff.mp h]
              _ = p e' *f evalExp e' (x.2.1, x.1, x.2.2) :=
                    listSum_ite_eq (expsOfDeg 3) (nodup_expsOfDeg 3) _ (hbij e' he') _
  have hmotz_swap : ∀ x : F × F × F, motzkinEval (x.2.1, x.1, x.2.2) = motzkinEval x := by
    intro x
    have hsw : ∀ a b d : Nat, evalExp ⟨a, b, d⟩ (x.2.1, x.1, x.2.2) = evalExp ⟨b, a, d⟩ x := by
      intro a b d; unfold evalExp
      rw [← fmul_assoc, fmul_comm (fpow x.2.1 a) (fpow x.1 b), fmul_assoc]
    unfold motzkinEval
    rw [hsw 4 2 0, hsw 2 4 0, hsw 0 0 6, hsw 2 2 2, fadd_comm (evalExp ⟨2, 4, 0⟩ x) (evalExp ⟨4, 2, 0⟩ x)]
  have ⟨h030, h021, h012⟩ := motzkin_kill_x0_corner pSwap C hC (by
    intro x h0 h1 h2
    rw [hswap_eval x, ← hmotz_swap x]
    exact hbound (x.2.1, x.1, x.2.2) h1 h0 h2)
  -- Remaining 4 coefficients: c1 = p(2,1,0), c2 = p(1,2,0), c3 = p(0,0,3), c4 = p(1,1,1)
  have h4eval : ∀ x : F × F × F,
      evalForm 3 p x =
      p ⟨0, 0, 3⟩ *f evalExp ⟨0, 0, 3⟩ x +f
      (p ⟨1, 1, 1⟩ *f evalExp ⟨1, 1, 1⟩ x +f
      (p ⟨1, 2, 0⟩ *f evalExp ⟨1, 2, 0⟩ x +f
      p ⟨2, 1, 0⟩ *f evalExp ⟨2, 1, 0⟩ x)) := by
    intro x
    unfold evalForm
    rw [expsOfDeg3_eq]
    change p ⟨0, 3, 0⟩ = fzero at h030
    change p ⟨0, 2, 1⟩ = fzero at h021
    change p ⟨0, 1, 2⟩ = fzero at h012
    simp only [List.map, listSum, h012, h021, h030, h102, h201, h300, fzero_mul, fzero_add, fadd_zero]
  -- Evaluate at the 4 zeros of M: (1,1,1), (1,1,-1), (1,-1,1), (-1,1,1)
  have hzero_at : ∀ s0 s1 s2 : F, s0 *f s0 = fone → s1 *f s1 = fone → s2 *f s2 = fone →
      evalForm 3 p (s0, s1, s2) = fzero := by
    intro s0 s1 s2 hs0 hs1 hs2
    have hne0 : s0 ≠ fzero := fun h => by rw [h, fzero_mul] at hs0; exact OrderedField.zero_ne_one hs0
    have hne1 : s1 ≠ fzero := fun h => by rw [h, fzero_mul] at hs1; exact OrderedField.zero_ne_one hs1
    have hne2 : s2 ≠ fzero := fun h => by rw [h, fzero_mul] at hs2; exact OrderedField.zero_ne_one hs2
    have heven : ∀ s : F, s *f s = fone → ∀ k : Nat, fpow s (2 * k) = fone := by
      intro s hs k
      rw [fpow_mul, fpow_two, hs, fpow_one_base]
    have hm0 : motzkinEval (s0, s1, s2) = fzero := by
      unfold motzkinEval evalExp
      rw [heven s0 hs0 2, heven s1 hs1 1, heven s0 hs0 1, heven s1 hs1 2,
          heven s2 hs2 3, heven s2 hs2 1]
      simp only [fpow, fone_mul, fmul_one]
      rw [fofNat_three, fsub_self]
    have hb := hbound (s0, s1, s2) hne0 hne1 hne2
    rw [hm0, fmul_zero] at hb
    have hsq0 : evalForm 3 p (s0, s1, s2) *f evalForm 3 p (s0, s1, s2) = fzero :=
      fle_antisymm hb (fsq_nonneg _)
    rcases fmul_eq_zero_iff.mp hsq0 with h | h <;> exact h
  have h1sq : (fone : F) *f fone = fone := fone_mul fone
  have hn1sq : (-f (fone : F)) *f (-f fone) = fone := by rw [fneg_mul_neg, fone_mul]
  let c1 : F := p ⟨2, 1, 0⟩
  let c2 : F := p ⟨1, 2, 0⟩
  let c3 : F := p ⟨0, 0, 3⟩
  let c4 : F := p ⟨1, 1, 1⟩
  have heq1 : c3 +f (c4 +f (c2 +f c1)) = fzero := by
    have h := hzero_at fone fone fone h1sq h1sq h1sq
    rw [h4eval] at h
    simpa [evalExp, fpow, fone_mul, fmul_one, c1, c2, c3, c4] using h
  have heq2 : (-f c3) +f ((-f c4) +f (c2 +f c1)) = fzero := by
    have h := hzero_at fone fone (-f fone) h1sq h1sq hn1sq
    rw [h4eval] at h
    simpa [evalExp, fpow, fone_mul, fmul_one, fmul_neg, fneg_mul, fneg_mul_neg, fneg_neg, c1, c2, c3, c4] using h
  have heq3 : c3 +f ((-f c4) +f (c2 +f (-f c1))) = fzero := by
    have h := hzero_at fone (-f fone) fone h1sq hn1sq h1sq
    rw [h4eval] at h
    simpa [evalExp, fpow, fone_mul, fmul_one, fmul_neg, fneg_mul, fneg_mul_neg, fneg_neg, c1, c2, c3, c4] using h
  have heq4 : c3 +f ((-f c4) +f ((-f c2) +f c1)) = fzero := by
    have h := hzero_at (-f fone) fone fone hn1sq h1sq h1sq
    rw [h4eval] at h
    simpa [evalExp, fpow, fone_mul, fmul_one, fmul_neg, fneg_mul, fneg_mul_neg, fneg_neg, c1, c2, c3, c4] using h
  -- Solve the 4x4 system:
  have h2ne : (fofNat 2 : F) ≠ fzero := flt_ne' (fofNat_pos (by decide))
  have hdouble_zero : ∀ a : F, a +f a = fzero → a = fzero := fun a ha => by
    have hmul : fofNat 2 *f a = fzero := by rw [fofNat_two, fright_distrib, fone_mul]; exact ha
    rcases fmul_eq_zero_iff.mp hmul with h2 | h
    · exact False.elim (h2ne h2)
    · exact h
  -- heq1 + heq2 gives 2*(c2 + c1) = 0 -> c2 + c1 = 0
  have hc12 : c2 +f c1 = fzero := by
    apply hdouble_zero
    have hsum : (c3 +f (c4 +f (c2 +f c1))) +f ((-f c3) +f ((-f c4) +f (c2 +f c1))) = fzero := by
      rw [heq1, heq2, fzero_add]
    have hsimp : (c3 +f (c4 +f (c2 +f c1))) +f ((-f c3) +f ((-f c4) +f (c2 +f c1))) =
        (c2 +f c1) +f (c2 +f c1) := by
      calc (c3 +f (c4 +f (c2 +f c1))) +f ((-f c3) +f ((-f c4) +f (c2 +f c1)))
          = (c3 +f (-f c3)) +f ((c4 +f (c2 +f c1)) +f ((-f c4) +f (c2 +f c1))) := by
              rw [fadd_assoc c3, ← fadd_assoc (c4 +f (c2 +f c1)) (-f c3),
                  fadd_comm (c4 +f (c2 +f c1)) (-f c3), fadd_assoc (-f c3), ← fadd_assoc c3]
        _ = (c4 +f (-f c4)) +f ((c2 +f c1) +f (c2 +f c1)) := by
              rw [fadd_right_neg, fzero_add, fadd_assoc c4, ← fadd_assoc (c2 +f c1) (-f c4),
                  fadd_comm (c2 +f c1) (-f c4), fadd_assoc (-f c4), ← fadd_assoc c4]
        _ = (c2 +f c1) +f (c2 +f c1) := by rw [fadd_right_neg, fzero_add]
    rw [← hsimp]; exact hsum
  -- From heq1 and hc12: c3 + c4 = 0
  have hc34 : c3 +f c4 = fzero := by
    rw [hc12, fadd_zero] at heq1; exact heq1
  -- heq3 + heq4 gives 2*(c3 - c4) = 0 -> c3 + (-c4) = 0
  have hc3m4 : c3 +f (-f c4) = fzero := by
    apply hdouble_zero
    have hsum : (c3 +f ((-f c4) +f (c2 +f (-f c1)))) +f (c3 +f ((-f c4) +f ((-f c2) +f c1))) = fzero := by
      rw [heq3, heq4, fzero_add]
    have hcancel12 : (c2 +f (-f c1)) +f ((-f c2) +f c1) = fzero := by
      calc (c2 +f (-f c1)) +f ((-f c2) +f c1)
          = (c2 +f (-f c2)) +f ((-f c1) +f c1) := by
              rw [fadd_assoc c2, ← fadd_assoc (-f c1) (-f c2), fadd_comm (-f c1) (-f c2),
                  fadd_assoc (-f c2), ← fadd_assoc c2]
        _ = fzero := by rw [fadd_right_neg, fadd_left_neg, fzero_add]
    have hsimp : (c3 +f ((-f c4) +f (c2 +f (-f c1)))) +f (c3 +f ((-f c4) +f ((-f c2) +f c1))) =
        (c3 +f (-f c4)) +f (c3 +f (-f c4)) := by
      rw [← fadd_assoc c3 (-f c4), ← fadd_assoc c3 (-f c4)]
      calc ((c3 +f (-f c4)) +f (c2 +f (-f c1))) +f ((c3 +f (-f c4)) +f ((-f c2) +f c1))
          = ((c3 +f (-f c4)) +f (c3 +f (-f c4))) +f ((c2 +f (-f c1)) +f ((-f c2) +f c1)) := by
              rw [fadd_assoc (c3 +f (-f c4)), ← fadd_assoc (c2 +f (-f c1)) (c3 +f (-f c4)),
                  fadd_comm (c2 +f (-f c1)) (c3 +f (-f c4)), fadd_assoc (c3 +f (-f c4)),
                  ← fadd_assoc (c3 +f (-f c4))]
        _ = (c3 +f (-f c4)) +f (c3 +f (-f c4)) := by rw [hcancel12, fadd_zero]
    rw [← hsimp]; exact hsum
  have hc3 : c3 = fzero := by
    apply hdouble_zero
    have h : (c3 +f c4) +f (c3 +f (-f c4)) = fzero := by rw [hc34, hc3m4, fzero_add]
    have hsimp : (c3 +f c4) +f (c3 +f (-f c4)) = c3 +f c3 := by
      rw [fadd_assoc c3, ← fadd_assoc c4 c3, fadd_comm c4 c3, fadd_assoc c3 c4,
          fadd_right_neg, fadd_zero]
    rw [← hsimp]; exact h
  have hc4 : c4 = fzero := by rw [hc3, fzero_add] at hc34; exact hc34
  have hc2m1 : c2 +f (-f c1) = fzero := by
    rw [hc3, hc4, fneg_zero, fzero_add, fzero_add] at heq3; exact heq3
  have hc2 : c2 = fzero := by
    apply hdouble_zero
    have h : (c2 +f c1) +f (c2 +f (-f c1)) = fzero := by rw [hc12, hc2m1, fzero_add]
    have hsimp : (c2 +f c1) +f (c2 +f (-f c1)) = c2 +f c2 := by
      rw [fadd_assoc c2, ← fadd_assoc c1 c2, fadd_comm c1 c2, fadd_assoc c2 c1,
          fadd_right_neg, fadd_zero]
    rw [← hsimp]; exact h
  have hc1 : c1 = fzero := by rw [hc2, fzero_add] at hc12; exact hc12
  -- Conclude p e = 0 for all e with e.deg = 3!
  intro e hdeg
  cases e with
  | mk e0 e1 e2 =>
    unfold Exp3.deg at hdeg; simp only [] at hdeg
    match e0, e1, e2 with
    | 3, 0, 0 => exact h300
    | 2, 0, 1 => exact h201
    | 1, 0, 2 => exact h102
    | 0, 3, 0 => exact h030
    | 0, 2, 1 => exact h021
    | 0, 1, 2 => exact h012
    | 2, 1, 0 => exact hc1
    | 1, 2, 0 => exact hc2
    | 0, 0, 3 => exact hc3
    | 1, 1, 1 => exact hc4
    | _ + 4, _, _ | _, _ + 4, _ | _, _, _ + 4
    | 3, _ + 1, _ | 3, 0, _ + 1
    | 2, 2, _ | 2, 3, _ | 2, 1, _ + 1 | 2, 0, 0 | 2, 0, _ + 2
    | 1, 3, _ | 1, 2, _ + 1 | 1, 1, 0 | 1, 1, _ + 2 | 1, 0, 0 | 1, 0, 1 | 1, 0, 3
    | 0, 2, 0 | 0, 2, _ + 2 | 0, 1, 0 | 0, 1, 1 | 0, 1, 3 | 0, 0, 0 | 0, 0, 1 | 0, 0, 2 =>
      omega

/-! ### Shifted & Permuted Motzkin SOS-Domination Vanishing -/

inductive CoordPerm where
  | p012 : CoordPerm
  | p021 : CoordPerm
  | p120 : CoordPerm

def applyPermPt (perm : CoordPerm) (x : F × F × F) : F × F × F :=
  match perm with
  | .p012 => (x.1, x.2.1, x.2.2)
  | .p021 => (x.1, x.2.2, x.2.1)
  | .p120 => (x.2.1, x.2.2, x.1)

def invPermPt (perm : CoordPerm) (y : F × F × F) : F × F × F :=
  match perm with
  | .p012 => (y.1, y.2.1, y.2.2)
  | .p021 => (y.1, y.2.2, y.2.1)
  | .p120 => (y.2.2, y.1, y.2.1)

/-- Exponent action satisfying `evalExp (permExp perm e) x = evalExp e (applyPermPt perm x)`. -/
def permExp (perm : CoordPerm) (e : Exp3) : Exp3 :=
  match perm with
  | .p012 => ⟨e.e0, e.e1, e.e2⟩
  | .p021 => ⟨e.e0, e.e2, e.e1⟩
  | .p120 => ⟨e.e2, e.e0, e.e1⟩

def invPermExp (perm : CoordPerm) (e : Exp3) : Exp3 :=
  match perm with
  | .p012 => ⟨e.e0, e.e1, e.e2⟩
  | .p021 => ⟨e.e0, e.e2, e.e1⟩
  | .p120 => ⟨e.e1, e.e2, e.e0⟩

theorem evalExp_permExp (perm : CoordPerm) (e : Exp3) (x : F × F × F) :
    evalExp (permExp perm e) x = evalExp e (applyPermPt perm x) := by
  cases perm <;> unfold permExp applyPermPt evalExp
  · rfl
  · rw [fmul_comm (fpow x.2.2 e.e1) (fpow x.2.1 e.e2)]
  · rw [fmul_comm (fpow x.1 e.e2), fmul_assoc]

theorem evalForm3_perm (perm : CoordPerm) (q : Exp3 → F) (y : F × F × F) :
    evalForm 3 (fun e => q (permExp perm e)) y = evalForm 3 q (invPermPt perm y) := by
  have hev : ∀ e : Exp3, evalExp e y = evalExp (permExp perm e) (invPermPt perm y) := by
    intro e
    cases perm <;> unfold permExp invPermPt evalExp
    · rfl
    · rw [fmul_comm (fpow y.2.2 e.e2) (fpow y.2.1 e.e1)]
    · rw [fmul_comm (fpow y.2.2 e.e2), fmul_assoc]
  have hbij : ∀ e : Exp3, e ∈ expsOfDeg 3 → permExp perm e ∈ expsOfDeg 3 := by
    intro e he; rw [mem_expsOfDeg] at he ⊢
    unfold Exp3.deg at he; cases perm <;> unfold permExp Exp3.deg <;> simp only [] <;> omega
  have hinv_bij : ∀ e : Exp3, e ∈ expsOfDeg 3 → invPermExp perm e ∈ expsOfDeg 3 := by
    intro e he; rw [mem_expsOfDeg] at he ⊢
    unfold Exp3.deg at he; cases perm <;> unfold invPermExp Exp3.deg <;> simp only [] <;> omega
  have hiff : ∀ e e' : Exp3, permExp perm e = e' ↔ invPermExp perm e' = e := by
    intro e e'; cases perm <;> cases e <;> cases e' <;> unfold permExp invPermExp <;> simp only [Exp3.mk.injEq]
    · constructor <;> (rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h2.symm, h3.symm⟩)
    · constructor <;> (rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h3.symm, h2.symm⟩)
    · constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2.symm, h3.symm, h1.symm⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h3.symm, h1.symm, h2.symm⟩
  unfold evalForm
  calc listSum ((expsOfDeg 3).map fun e => q (permExp perm e) *f evalExp e y)
      = listSum ((expsOfDeg 3).map fun e =>
          listSum ((expsOfDeg 3).map fun e' =>
            if permExp perm e = e' then q e' *f evalExp e' (invPermPt perm y) else fzero)) := by
          apply listSum_map_congr; intro e he
          symm
          calc listSum ((expsOfDeg 3).map fun e' =>
                  if permExp perm e = e' then q e' *f evalExp e' (invPermPt perm y) else fzero)
              = listSum ((expsOfDeg 3).map fun e' =>
                  if permExp perm e = e' then q (permExp perm e) *f evalExp (permExp perm e) (invPermPt perm y) else fzero) := by
                  apply listSum_map_congr; intro e' _
                  by_cases h : permExp perm e = e'
                  · simp [h]
                  · simp [h]
            _ = q (permExp perm e) *f evalExp (permExp perm e) (invPermPt perm y) :=
                  listSum_ite_eq (expsOfDeg 3) (nodup_expsOfDeg 3) _ (hbij e he) _
            _ = q (permExp perm e) *f evalExp e y := by rw [← hev e]
    _ = listSum ((expsOfDeg 3).map fun e' =>
          listSum ((expsOfDeg 3).map fun e =>
            if permExp perm e = e' then q e' *f evalExp e' (invPermPt perm y) else fzero)) :=
          listSum_map_swap _ _ _
    _ = listSum ((expsOfDeg 3).map fun e' => q e' *f evalExp e' (invPermPt perm y)) := by
          apply listSum_map_congr; intro e' he'
          calc listSum ((expsOfDeg 3).map fun e =>
                  if permExp perm e = e' then q e' *f evalExp e' (invPermPt perm y) else fzero)
              = listSum ((expsOfDeg 3).map fun e =>
                  if invPermExp perm e' = e then q e' *f evalExp e' (invPermPt perm y) else fzero) := by
                  apply listSum_map_congr; intro e _
                  by_cases h : invPermExp perm e' = e
                  · simp [h, (hiff e e').mpr h]
                  · simp [h, mt (hiff e e').mp h]
            _ = q e' *f evalExp e' (invPermPt perm y) :=
                  listSum_ite_eq (expsOfDeg 3) (nodup_expsOfDeg 3) _ (hinv_bij e' he') _

/-- Divisibility by x0^m for a degree-5 form dominated by B(x1,x2) * x0^(2*m) on x0 in (0, 1]. -/
private theorem form5_divisible_e0 (p : Exp3 → F) (m : Nat) (hm : m ≤ 5)
    (hbound : ∀ x1 : F, ∃ B : F, fzero ≤f B ∧
      ∀ t : F, fzero <f t → t ≤f fone →
        evalForm 5 p (t, x1, fone) *f evalForm 5 p (t, x1, fone) ≤f B *f fpow t (2 * m)) :
    ∀ e : Exp3, e.deg = 5 → e.e0 < m → p e = fzero := by
  intro e hdeg he0
  have hinner_zero : ∀ x1 : F, polyEval (5 - e.e0) (fun e1 => p ⟨e.e0, e1, 5 - e.e0 - e1⟩) x1 = fzero := by
    intro x1
    obtain ⟨B, hB, hBt⟩ := hbound x1
    have hvan := poly_vanish_bound 5 m hm
      (fun k => polyEval (5 - k) (fun e1 => p ⟨k, e1, 5 - k - e1⟩) x1) B hB (by
        intro t ht0 ht1
        rw [← evalForm_as_nested_poly 5 p t x1]
        exact hBt t ht0 ht1)
    exact hvan e.e0 he0
  have hcoeff := poly_zero_of_eval_zero (5 - e.e0) (fun e1 => p ⟨e.e0, e1, 5 - e.e0 - e1⟩) hinner_zero
  have heq : (⟨e.e0, e.e1, 5 - e.e0 - e.e1⟩ : Exp3) = e := by
    cases e; unfold Exp3.deg at hdeg; simp only [] at hdeg ⊢; congr 1; omega
  rw [← heq]
  exact hcoeff e.e1 (by unfold Exp3.deg at hdeg; omega)

/-- Permuting variables in evalForm 5. -/
private theorem evalForm5_perm_var (p : Exp3 → F) (perm : CoordPerm) (x : F × F × F) :
    evalForm 5 (fun e => p (permExp perm e)) x = evalForm 5 p (invPermPt perm x) := by
  have hev : ∀ e : Exp3, evalExp e x = evalExp (permExp perm e) (invPermPt perm x) := by
    intro e
    cases perm <;> unfold permExp invPermPt evalExp
    · rfl
    · rw [fmul_comm (fpow x.2.2 e.e2) (fpow x.2.1 e.e1)]
    · rw [fmul_comm (fpow x.2.2 e.e2), fmul_assoc]
  have hbij : ∀ e : Exp3, e ∈ expsOfDeg 5 → permExp perm e ∈ expsOfDeg 5 := by
    intro e he; rw [mem_expsOfDeg] at he ⊢
    unfold Exp3.deg at he; cases perm <;> unfold permExp Exp3.deg <;> simp only [] <;> omega
  have hinv_bij : ∀ e : Exp3, e ∈ expsOfDeg 5 → invPermExp perm e ∈ expsOfDeg 5 := by
    intro e he; rw [mem_expsOfDeg] at he ⊢
    unfold Exp3.deg at he; cases perm <;> unfold invPermExp Exp3.deg <;> simp only [] <;> omega
  have hiff : ∀ e e' : Exp3, permExp perm e = e' ↔ invPermExp perm e' = e := by
    intro e e'; cases perm <;> cases e <;> cases e' <;> unfold permExp invPermExp <;> simp only [Exp3.mk.injEq]
    · constructor <;> (rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h2.symm, h3.symm⟩)
    · constructor <;> (rintro ⟨h1, h2, h3⟩; exact ⟨h1.symm, h3.symm, h2.symm⟩)
    · constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2.symm, h3.symm, h1.symm⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h3.symm, h1.symm, h2.symm⟩
  unfold evalForm
  calc listSum ((expsOfDeg 5).map fun e => p (permExp perm e) *f evalExp e x)
      = listSum ((expsOfDeg 5).map fun e =>
          listSum ((expsOfDeg 5).map fun e' =>
            if permExp perm e = e' then p e' *f evalExp e' (invPermPt perm x) else fzero)) := by
          apply listSum_map_congr; intro e he
          symm
          calc listSum ((expsOfDeg 5).map fun e' =>
                  if permExp perm e = e' then p e' *f evalExp e' (invPermPt perm x) else fzero)
              = listSum ((expsOfDeg 5).map fun e' =>
                  if permExp perm e = e' then p (permExp perm e) *f evalExp (permExp perm e) (invPermPt perm x) else fzero) := by
                  apply listSum_map_congr; intro e' _
                  by_cases h : permExp perm e = e'
                  · simp [h]
                  · simp [h]
            _ = p (permExp perm e) *f evalExp (permExp perm e) (invPermPt perm x) :=
                  listSum_ite_eq (expsOfDeg 5) (nodup_expsOfDeg 5) _ (hbij e he) _
            _ = p (permExp perm e) *f evalExp e x := by rw [← hev e]
    _ = listSum ((expsOfDeg 5).map fun e' =>
          listSum ((expsOfDeg 5).map fun e =>
            if permExp perm e = e' then p e' *f evalExp e' (invPermPt perm x) else fzero)) :=
          listSum_map_swap _ _ _
    _ = listSum ((expsOfDeg 5).map fun e' => p e' *f evalExp e' (invPermPt perm x)) := by
          apply listSum_map_congr; intro e' he'
          calc listSum ((expsOfDeg 5).map fun e =>
                  if permExp perm e = e' then p e' *f evalExp e' (invPermPt perm x) else fzero)
              = listSum ((expsOfDeg 5).map fun e =>
                  if invPermExp perm e' = e then p e' *f evalExp e' (invPermPt perm x) else fzero) := by
                  apply listSum_map_congr; intro e _
                  by_cases h : invPermExp perm e' = e
                  · simp [h, (hiff e e').mpr h]
                  · simp [h, mt (hiff e e').mp h]
            _ = p e' *f evalExp e' (invPermPt perm x) :=
                  listSum_ite_eq (expsOfDeg 5) (nodup_expsOfDeg 5) _ (hinv_bij e' he') _

/-- Uniform upper bound on `motzkinEval (a, b, c)` when all coordinates have `|a|, |b|, |c| <= R`. -/
private theorem motzkin_box_bound (x : F × F × F) (R : F)
    (hR : fone ≤f R) (h0 : fabs x.1 ≤f R) (h1 : fabs x.2.1 ≤f R) (h2 : fabs x.2.2 ≤f R) :
    motzkinEval x ≤f fofNat 6 *f fpow R 6 := by
  have hR_nn : fzero ≤f R := fle_trans (fle_of_lt fzero_lt_one) hR
  have hpow_abs : ∀ a : F, fabs a ≤f R → ∀ n : Nat, fabs (fpow a n) ≤f fpow R n := by
    intro a ha n
    induction n with
    | zero =>
      simp only [fpow]
      rw [fabs_of_nonneg (fle_of_lt fzero_lt_one)]
      exact fle_refl fone
    | succ k ih =>
      simp only [fpow]
      have hmul_abs : fabs (fpow a k *f a) = fabs (fpow a k) *f fabs a := by
        by_cases h : a <f fzero
        · have ha_neg : fzero ≤f -f a := fle_of_lt (fneg_pos_iff.mpr h)
          rw [fabs_of_lt_zero h]
          calc fabs (fpow a k *f a)
              = fabs (-f (fpow a k *f a)) := (fabs_neg _).symm
            _ = fabs (fpow a k *f (-f a)) := by rw [fmul_neg]
            _ = fabs (fpow a k) *f (-f a) := fabs_mul_of_nonneg ha_neg
        · rw [fabs_of_nonneg (fle_of_not_lt h)]
          exact fabs_mul_of_nonneg (fle_of_not_lt h)
      rw [hmul_abs]
      exact fle_trans (fmul_le_mul_of_nonneg_right ih (fabs_nonneg a))
                      (fmul_le_mul_of_nonneg_left ha (fpow_nonneg hR_nn k))
  have hexp_bound : ∀ e : Exp3, e.deg = 6 → fabs (evalExp e x) ≤f fpow R 6 := by
    intro e hdeg
    unfold evalExp
    have hmul_abs : ∀ u v : F, fabs (u *f v) = fabs u *f fabs v := fun u v => by
      by_cases h : v <f fzero
      · rw [fabs_of_lt_zero h]
        calc fabs (u *f v) = fabs (-f (u *f v)) := (fabs_neg _).symm
          _ = fabs (u *f (-f v)) := by rw [fmul_neg]
          _ = fabs u *f (-f v) := fabs_mul_of_nonneg (fle_of_lt (fneg_pos_iff.mpr h))
      · rw [fabs_of_nonneg (fle_of_not_lt h)]
        exact fabs_mul_of_nonneg (fle_of_not_lt h)
    rw [hmul_abs, hmul_abs]
    have b0 := hpow_abs x.1 h0 e.e0
    have b1 := hpow_abs x.2.1 h1 e.e1
    have b2 := hpow_abs x.2.2 h2 e.e2
    have h12 : fabs (fpow x.2.1 e.e1) *f fabs (fpow x.2.2 e.e2) ≤f fpow R (e.e1 + e.e2) := by
      rw [fpow_add]
      exact fle_trans (fmul_le_mul_of_nonneg_right b1 (fabs_nonneg _))
                      (fmul_le_mul_of_nonneg_left b2 (fpow_nonneg hR_nn e.e1))
    have h012 : fabs (fpow x.1 e.e0) *f (fabs (fpow x.2.1 e.e1) *f fabs (fpow x.2.2 e.e2))
        ≤f fpow R (e.e0 + (e.e1 + e.e2)) := by
      rw [fpow_add]
      exact fle_trans (fmul_le_mul_of_nonneg_right b0 (fmul_nonneg (fabs_nonneg _) (fabs_nonneg _)))
                      (fmul_le_mul_of_nonneg_left h12 (fpow_nonneg hR_nn e.e0))
    have hsum : e.e0 + (e.e1 + e.e2) = 6 := by unfold Exp3.deg at hdeg; omega
    rw [hsum] at h012
    exact h012
  have hb1 := fle_trans (fle_fabs _) (hexp_bound ⟨4, 2, 0⟩ rfl)
  have hb2 := fle_trans (fle_fabs _) (hexp_bound ⟨2, 4, 0⟩ rfl)
  have hb3 := fle_trans (fle_fabs _) (hexp_bound ⟨0, 0, 6⟩ rfl)
  have hb4 : -f (fofNat 3 *f evalExp ⟨2, 2, 2⟩ x) ≤f fofNat 3 *f fpow R 6 := by
    rw [← fmul_neg]
    exact fmul_le_mul_of_nonneg_left (fle_trans (fneg_le_fabs _) (hexp_bound ⟨2, 2, 2⟩ rfl)) (fofNat_nonneg 3)
  unfold motzkinEval fsub
  have hsum := fadd_le_add (fadd_le_add (fadd_le_add hb1 hb2) hb3) hb4
  have h6eq : fpow R 6 +f fpow R 6 +f fpow R 6 +f fofNat 3 *f fpow R 6 = fofNat 6 *f fpow R 6 := by
    have h3 : fpow R 6 +f fpow R 6 +f fpow R 6 = fofNat 3 *f fpow R 6 := by
      rw [fofNat_three, fright_distrib, fright_distrib, fone_mul]
    rw [h3, ← fright_distrib]
    congr 1
    change (((fzero +f fone) +f fone) +f fone) +f (((fzero +f fone) +f fone) +f fone) =
           ((((((fzero +f fone) +f fone) +f fone) +f fone) +f fone) +f fone)
    rw [fzero_add, ← fadd_assoc, ← fadd_assoc]
  rw [h6eq] at hsum
  exact hsum

/-- Shifted and permuted Motzkin SOS-domination vanishing theorem for degree-5 forms. -/
theorem shifted_motzkin_sos_dom_vanish (p : Exp3 → F) (gamma : Exp3) (hgam : gamma.deg = 2)
    (perm : CoordPerm) (C : F) (hC : fzero ≤f C)
    (hbound : ∀ x : F × F × F,
      evalForm 5 p x *f evalForm 5 p x ≤f
        C *f ((evalExp gamma x *f evalExp gamma x) *f motzkinEval (applyPermPt perm x))) :
    ∀ e : Exp3, e.deg = 5 → p e = fzero := by
  -- Step 1: Show p e = 0 whenever e.e0 < gamma.e0, e.e1 < gamma.e1, or e.e2 < gamma.e2
  have hbox_at : ∀ x : F × F × F,
      motzkinEval (applyPermPt perm x) ≤f
        fofNat 6 *f fpow (fmax fone (fmax (fabs x.1) (fmax (fabs x.2.1) (fabs x.2.2)))) 6 := by
    intro x
    let R := fmax fone (fmax (fabs x.1) (fmax (fabs x.2.1) (fabs x.2.2)))
    have hR1 : fone ≤f R := fle_fmax_left _ _
    have hRx0 : fabs x.1 ≤f R := fle_trans (fle_fmax_left _ _) (fle_fmax_right _ _)
    have hRx1 : fabs x.2.1 ≤f R := fle_trans (fle_trans (fle_fmax_left _ _) (fle_fmax_right _ _)) (fle_fmax_right _ _)
    have hRx2 : fabs x.2.2 ≤f R := fle_trans (fle_trans (fle_fmax_right _ _) (fle_fmax_right _ _)) (fle_fmax_right _ _)
    cases perm <;> unfold applyPermPt
    · exact motzkin_box_bound _ R hR1 hRx0 hRx1 hRx2
    · exact motzkin_box_bound _ R hR1 hRx0 hRx2 hRx1
    · exact motzkin_box_bound _ R hR1 hRx1 hRx2 hRx0
  -- Helper: vanishing along any coordinate k (after applying a CoordPerm)
  have hvan_e0 : ∀ e : Exp3, e.deg = 5 → e.e0 < gamma.e0 → p e = fzero := by
    apply form5_divisible_e0 p gamma.e0 (by unfold Exp3.deg at hgam; omega)
    intro x1
    let R : F := fmax fone (fabs x1)
    have hR1 : fone ≤f R := fle_fmax_left _ _
    have hR_nn : fzero ≤f R := fle_trans (fle_of_lt fzero_lt_one) hR1
    let B : F := C *f ((fpow x1 (2 * gamma.e1)) *f (fofNat 6 *f fpow R 6))
    have hB_nn : fzero ≤f B := by
      have hsq : fzero ≤f fpow x1 (2 * gamma.e1) := by
        rw [fpow_mul, fpow_two]; exact fpow_nonneg (fsq_nonneg x1) gamma.e1
      exact fmul_nonneg hC (fmul_nonneg hsq (fmul_nonneg (fofNat_nonneg 6) (fpow_nonneg hR_nn 6)))
    refine ⟨B, hB_nn, fun t ht0 ht1 => ?_⟩
    have hfabs_t : fabs t ≤f R := by
      rw [fabs_of_nonneg (fle_of_lt ht0)]; exact fle_trans ht1 hR1
    have hfabs_1 : fabs (fone : F) ≤f R := by
      rw [fabs_of_nonneg (fle_of_lt fzero_lt_one)]; exact hR1
    have hfabs_x1 : fabs x1 ≤f R := fle_fmax_right _ _
    have hm_ub : motzkinEval (applyPermPt perm (t, x1, fone)) ≤f fofNat 6 *f fpow R 6 := by
      cases perm <;> unfold applyPermPt
      · exact motzkin_box_bound _ R hR1 hfabs_t hfabs_x1 hfabs_1
      · exact motzkin_box_bound _ R hR1 hfabs_t hfabs_1 hfabs_x1
      · exact motzkin_box_bound _ R hR1 hfabs_x1 hfabs_1 hfabs_t
    have hgam_sq : evalExp gamma (t, x1, fone) *f evalExp gamma (t, x1, fone) =
        fpow x1 (2 * gamma.e1) *f fpow t (2 * gamma.e0) := by
      unfold evalExp
      rw [fpow_one_base, fmul_one]
      have hsq2 : ∀ u v : F, (u *f v) *f (u *f v) = (u *f u) *f (v *f v) := fun u v => by
        calc (u *f v) *f (u *f v)
            = u *f (v *f (u *f v)) := fmul_assoc _ _ _
          _ = u *f ((v *f u) *f v) := by rw [← fmul_assoc v u v]
          _ = u *f ((u *f v) *f v) := by rw [fmul_comm v u]
          _ = u *f (u *f (v *f v)) := by rw [fmul_assoc u v v]
          _ = (u *f u) *f (v *f v) := (fmul_assoc _ _ _).symm
      rw [hsq2, ← fpow_two, ← fpow_mul, ← fpow_two, ← fpow_mul,
          Nat.mul_comm gamma.e0 2, Nat.mul_comm gamma.e1 2, fmul_comm]
    have hb := hbound (t, x1, fone)
    have hgsq_nn : fzero ≤f evalExp gamma (t, x1, fone) *f evalExp gamma (t, x1, fone) := fsq_nonneg _
    have hub := fmul_le_mul_of_nonneg_left (fmul_le_mul_of_nonneg_left hm_ub hgsq_nn) hC
    rw [hgam_sq] at hb hub
    have hrearr : C *f ((fpow x1 (2 * gamma.e1) *f fpow t (2 * gamma.e0)) *f (fofNat 6 *f fpow R 6)) =
        B *f fpow t (2 * gamma.e0) := by
      unfold B
      rw [fmul_assoc (fpow x1 (2 * gamma.e1)), fmul_comm (fpow t (2 * gamma.e0)) (fofNat 6 *f fpow R 6),
          ← fmul_assoc (fpow x1 (2 * gamma.e1)), ← fmul_assoc C]
    rw [hrearr] at hub
    exact fle_trans hb hub
  -- Similarly for e1 < gamma.e1 (swap x0 <-> x1 using a helper form p1)
  have hvan_e1 : ∀ e : Exp3, e.deg = 5 → e.e1 < gamma.e1 → p e = fzero := by
    let p1 : Exp3 → F := fun e => p ⟨e.e1, e.e0, e.e2⟩
    have hp1_eval : ∀ t x1 : F, evalForm 5 p1 (t, x1, fone) = evalForm 5 p (x1, t, fone) := by
      intro t x1
      -- Swap x0 <-> x1 in evalForm 5
      have hsw : ∀ e : Exp3, evalExp e (t, x1, fone) = evalExp ⟨e.e1, e.e0, e.e2⟩ (x1, t, fone) := by
        intro e; unfold evalExp; rw [← fmul_assoc, fmul_comm (fpow t e.e0) (fpow x1 e.e1), fmul_assoc]
      have hbij : ∀ e : Exp3, e ∈ expsOfDeg 5 → (⟨e.e1, e.e0, e.e2⟩ : Exp3) ∈ expsOfDeg 5 := by
        intro e he; rw [mem_expsOfDeg] at he ⊢; unfold Exp3.deg at he ⊢; simp only []; omega
      unfold evalForm p1
      calc listSum ((expsOfDeg 5).map fun e => p ⟨e.e1, e.e0, e.e2⟩ *f evalExp e (t, x1, fone))
          = listSum ((expsOfDeg 5).map fun e =>
              listSum ((expsOfDeg 5).map fun e' =>
                if (⟨e.e1, e.e0, e.e2⟩ : Exp3) = e' then p e' *f evalExp e' (x1, t, fone) else fzero)) := by
              apply listSum_map_congr; intro e he
              symm
              calc listSum ((expsOfDeg 5).map fun e' =>
                      if (⟨e.e1, e.e0, e.e2⟩ : Exp3) = e' then p e' *f evalExp e' (x1, t, fone) else fzero)
                  = listSum ((expsOfDeg 5).map fun e' =>
                      if (⟨e.e1, e.e0, e.e2⟩ : Exp3) = e' then p ⟨e.e1, e.e0, e.e2⟩ *f evalExp ⟨e.e1, e.e0, e.e2⟩ (x1, t, fone) else fzero) := by
                      apply listSum_map_congr; intro e' _
                      by_cases h : (⟨e.e1, e.e0, e.e2⟩ : Exp3) = e'
                      · simp [h]
                      · simp [h]
                _ = p ⟨e.e1, e.e0, e.e2⟩ *f evalExp ⟨e.e1, e.e0, e.e2⟩ (x1, t, fone) :=
                      listSum_ite_eq (expsOfDeg 5) (nodup_expsOfDeg 5) _ (hbij e he) _
                _ = p ⟨e.e1, e.e0, e.e2⟩ *f evalExp e (t, x1, fone) := by rw [← hsw e]
        _ = listSum ((expsOfDeg 5).map fun e' =>
              listSum ((expsOfDeg 5).map fun e =>
                if (⟨e.e1, e.e0, e.e2⟩ : Exp3) = e' then p e' *f evalExp e' (x1, t, fone) else fzero)) :=
              listSum_map_swap _ _ _
        _ = listSum ((expsOfDeg 5).map fun e' => p e' *f evalExp e' (x1, t, fone)) := by
              apply listSum_map_congr; intro e' he'
              calc listSum ((expsOfDeg 5).map fun e =>
                      if (⟨e.e1, e.e0, e.e2⟩ : Exp3) = e' then p e' *f evalExp e' (x1, t, fone) else fzero)
                  = listSum ((expsOfDeg 5).map fun e =>
                      if (⟨e'.e1, e'.e0, e'.e2⟩ : Exp3) = e then p e' *f evalExp e' (x1, t, fone) else fzero) := by
                      apply listSum_map_congr; intro e _
                      have hiff : (⟨e.e1, e.e0, e.e2⟩ : Exp3) = e' ↔ (⟨e'.e1, e'.e0, e'.e2⟩ : Exp3) = e := by
                        cases e; cases e'; simp; constructor <;> (rintro ⟨h1, h2, h3⟩; exact ⟨h2.symm, h1.symm, h3.symm⟩)
                      by_cases h : (⟨e'.e1, e'.e0, e'.e2⟩ : Exp3) = e
                      · simp [h, hiff.mpr h]
                      · simp [h, mt hiff.mp h]
                _ = p e' *f evalExp e' (x1, t, fone) :=
                      listSum_ite_eq (expsOfDeg 5) (nodup_expsOfDeg 5) _ (hbij e' he') _
    have hdiv1 := form5_divisible_e0 p1 gamma.e1 (by unfold Exp3.deg at hgam; omega) (by
      intro x1
      let R : F := fmax fone (fabs x1)
      have hR1 : fone ≤f R := fle_fmax_left _ _
      have hR_nn : fzero ≤f R := fle_trans (fle_of_lt fzero_lt_one) hR1
      let B : F := C *f ((fpow x1 (2 * gamma.e0)) *f (fofNat 6 *f fpow R 6))
      have hB_nn : fzero ≤f B := by
        have hsq : fzero ≤f fpow x1 (2 * gamma.e0) := by
          rw [fpow_mul, fpow_two]; exact fpow_nonneg (fsq_nonneg x1) gamma.e0
        exact fmul_nonneg hC (fmul_nonneg hsq (fmul_nonneg (fofNat_nonneg 6) (fpow_nonneg hR_nn 6)))
      refine ⟨B, hB_nn, fun t ht0 ht1 => ?_⟩
      rw [hp1_eval t x1]
      have hfabs_t : fabs t ≤f R := by rw [fabs_of_nonneg (fle_of_lt ht0)]; exact fle_trans ht1 hR1
      have hfabs_1 : fabs (fone : F) ≤f R := by rw [fabs_of_nonneg (fle_of_lt fzero_lt_one)]; exact hR1
      have hfabs_x1 : fabs x1 ≤f R := fle_fmax_right _ _
      have hm_ub : motzkinEval (applyPermPt perm (x1, t, fone)) ≤f fofNat 6 *f fpow R 6 := by
        cases perm <;> unfold applyPermPt
        · exact motzkin_box_bound _ R hR1 hfabs_x1 hfabs_t hfabs_1
        · exact motzkin_box_bound _ R hR1 hfabs_x1 hfabs_1 hfabs_t
        · exact motzkin_box_bound _ R hR1 hfabs_t hfabs_1 hfabs_x1
      have hgam_sq : evalExp gamma (x1, t, fone) *f evalExp gamma (x1, t, fone) =
          fpow x1 (2 * gamma.e0) *f fpow t (2 * gamma.e1) := by
        unfold evalExp; rw [fpow_one_base, fmul_one]
        have hsq2 : ∀ u v : F, (u *f v) *f (u *f v) = (u *f u) *f (v *f v) := fun u v => by
          calc (u *f v) *f (u *f v)
              = u *f (v *f (u *f v)) := fmul_assoc _ _ _
            _ = u *f ((v *f u) *f v) := by rw [← fmul_assoc v u v]
            _ = u *f ((u *f v) *f v) := by rw [fmul_comm v u]
            _ = u *f (u *f (v *f v)) := by rw [fmul_assoc u v v]
            _ = (u *f u) *f (v *f v) := (fmul_assoc _ _ _).symm
        rw [hsq2, ← fpow_two, ← fpow_mul, ← fpow_two, ← fpow_mul,
            Nat.mul_comm gamma.e0 2, Nat.mul_comm gamma.e1 2]
      have hb := hbound (x1, t, fone)
      have hub := fmul_le_mul_of_nonneg_left (fmul_le_mul_of_nonneg_left hm_ub (fsq_nonneg (evalExp gamma (x1, t, fone)))) hC
      rw [hgam_sq] at hb hub
      have hrearr : C *f ((fpow x1 (2 * gamma.e0) *f fpow t (2 * gamma.e1)) *f (fofNat 6 *f fpow R 6)) =
          B *f fpow t (2 * gamma.e1) := by
        unfold B
        rw [fmul_assoc (fpow x1 (2 * gamma.e0)), fmul_comm (fpow t (2 * gamma.e1)) (fofNat 6 *f fpow R 6),
            ← fmul_assoc (fpow x1 (2 * gamma.e0)), ← fmul_assoc C]
      rw [hrearr] at hub
      exact fle_trans hb hub)
    intro e hdeg he1
    exact hdiv1 ⟨e.e1, e.e0, e.e2⟩ (by unfold Exp3.deg at hdeg ⊢; simp only []; omega) he1
  -- Similarly for e2 < gamma.e2 (cyclic perm p120 puts e2 in slot 0: permExp p120 (a,b,c) = (c,a,b))
  have hvan_e2 : ∀ e : Exp3, e.deg = 5 → e.e2 < gamma.e2 → p e = fzero := by
    let p2 : Exp3 → F := fun e => p (permExp .p120 e)
    --Wait: permExp .p120 ⟨e2, e0, e1⟩ = ⟨e1, e2, e0⟩; better: permExp .p120 ⟨e0, e1, e2⟩ = ⟨e2, e0, e1⟩,
    -- so p2 ⟨e.e1, e.e2, e.e0⟩ = p ⟨e.e0, e.e1, e.e2⟩, wait: we want e2 in slot 0 of p2!
    -- invPermPt .p120 (t, x1, 1) = (1, t, x1); wait: let's use swap x0 <-> x2 directly via evalForm5_perm_var!
    -- If we use p2 e = p (permExp .p120 (permExp .p120 e)):
    -- permExp .p120 (permExp .p120 ⟨a, b, c⟩) = permExp .p120 ⟨c, a, b⟩ = ⟨b, c, a⟩!
    -- So (a, b, c) = (e.e2, e.e0, e.e1) maps to ⟨e.e0, e.e1, e.e2⟩!
    -- And invPermPt .p120 (invPermPt .p120 (t, x1, 1)) = invPermPt .p120 (1, t, x1) = (x1, 1, t)!!
    let p2' : Exp3 → F := fun e => p (permExp .p120 (permExp .p120 e))
    have hp2_eval : ∀ t x1 : F, evalForm 5 p2' (t, x1, fone) = evalForm 5 p (x1, fone, t) := by
      intro t x1
      have h1 := evalForm5_perm_var (fun e => p (permExp .p120 e)) .p120 (t, x1, fone)
      have h2 := evalForm5_perm_var p .p120 (invPermPt .p120 (t, x1, fone))
      exact Eq.trans h1 h2
    have hdiv2 := form5_divisible_e0 p2' gamma.e2 (by unfold Exp3.deg at hgam; omega) (by
      intro x1
      let R : F := fmax fone (fabs x1)
      have hR1 : fone ≤f R := fle_fmax_left _ _
      have hR_nn : fzero ≤f R := fle_trans (fle_of_lt fzero_lt_one) hR1
      let B : F := C *f ((fpow x1 (2 * gamma.e0)) *f (fofNat 6 *f fpow R 6))
      have hB_nn : fzero ≤f B := by
        have hsq : fzero ≤f fpow x1 (2 * gamma.e0) := by
          rw [fpow_mul, fpow_two]; exact fpow_nonneg (fsq_nonneg x1) gamma.e0
        exact fmul_nonneg hC (fmul_nonneg hsq (fmul_nonneg (fofNat_nonneg 6) (fpow_nonneg hR_nn 6)))
      refine ⟨B, hB_nn, fun t ht0 ht1 => ?_⟩
      rw [hp2_eval t x1]
      have hfabs_t : fabs t ≤f R := by rw [fabs_of_nonneg (fle_of_lt ht0)]; exact fle_trans ht1 hR1
      have hfabs_1 : fabs (fone : F) ≤f R := by rw [fabs_of_nonneg (fle_of_lt fzero_lt_one)]; exact hR1
      have hfabs_x1 : fabs x1 ≤f R := fle_fmax_right _ _
      have hm_ub : motzkinEval (applyPermPt perm (x1, fone, t)) ≤f fofNat 6 *f fpow R 6 := by
        cases perm <;> unfold applyPermPt
        · exact motzkin_box_bound _ R hR1 hfabs_x1 hfabs_1 hfabs_t
        · exact motzkin_box_bound _ R hR1 hfabs_x1 hfabs_t hfabs_1
        · exact motzkin_box_bound _ R hR1 hfabs_1 hfabs_t hfabs_x1
      have hgam_sq : evalExp gamma (x1, fone, t) *f evalExp gamma (x1, fone, t) =
          fpow x1 (2 * gamma.e0) *f fpow t (2 * gamma.e2) := by
        unfold evalExp; rw [fpow_one_base, fone_mul]
        have hsq2 : ∀ u v : F, (u *f v) *f (u *f v) = (u *f u) *f (v *f v) := fun u v => by
          calc (u *f v) *f (u *f v)
              = u *f (v *f (u *f v)) := fmul_assoc _ _ _
            _ = u *f ((v *f u) *f v) := by rw [← fmul_assoc v u v]
            _ = u *f ((u *f v) *f v) := by rw [fmul_comm v u]
            _ = u *f (u *f (v *f v)) := by rw [fmul_assoc u v v]
            _ = (u *f u) *f (v *f v) := (fmul_assoc _ _ _).symm
        rw [hsq2, ← fpow_two, ← fpow_mul, ← fpow_two, ← fpow_mul,
            Nat.mul_comm gamma.e0 2, Nat.mul_comm gamma.e2 2]
      have hb := hbound (x1, fone, t)
      have hub := fmul_le_mul_of_nonneg_left (fmul_le_mul_of_nonneg_left hm_ub (fsq_nonneg (evalExp gamma (x1, fone, t)))) hC
      rw [hgam_sq] at hb hub
      have hrearr : C *f ((fpow x1 (2 * gamma.e0) *f fpow t (2 * gamma.e2)) *f (fofNat 6 *f fpow R 6)) =
          B *f fpow t (2 * gamma.e2) := by
        unfold B
        rw [fmul_assoc (fpow x1 (2 * gamma.e0)), fmul_comm (fpow t (2 * gamma.e2)) (fofNat 6 *f fpow R 6),
            ← fmul_assoc (fpow x1 (2 * gamma.e0)), ← fmul_assoc C]
      rw [hrearr] at hub
      exact fle_trans hb hub)
    intro e hdeg he2
    exact hdiv2 ⟨e.e2, e.e0, e.e1⟩ (by unfold Exp3.deg at hdeg ⊢; simp only []; omega) he2
  -- Step 2: Factor out X^gamma! Define q e = p (e.add gamma)
  let q : Exp3 → F := fun e => p (e.add gamma)
  have hfactor : ∀ x : F × F × F, evalForm 5 p x = evalExp gamma x *f evalForm 3 q x := by
    intro x
    unfold evalForm q
    rw [listSum_map_mul_left]
    have hmem5 : ∀ e : Exp3, e ∈ expsOfDeg 3 → e.add gamma ∈ expsOfDeg 5 := by
      intro e he; rw [mem_expsOfDeg] at he ⊢
      unfold Exp3.deg at he hgam; unfold Exp3.deg Exp3.add; simp only []; omega
    calc listSum ((expsOfDeg 5).map fun e' => p e' *f evalExp e' x)
        = listSum ((expsOfDeg 5).map fun e' =>
            listSum ((expsOfDeg 3).map fun e =>
              if e.add gamma = e' then evalExp gamma x *f (p (e.add gamma) *f evalExp e x) else fzero)) := by
            apply listSum_map_congr; intro e' he'
            have hdeg' : e'.deg = 5 := mem_expsOfDeg.mp he'
            by_cases hge : gamma.e0 ≤ e'.e0 ∧ gamma.e1 ≤ e'.e1 ∧ gamma.e2 ≤ e'.e2
            · let e0 : Exp3 := ⟨e'.e0 - gamma.e0, e'.e1 - gamma.e1, e'.e2 - gamma.e2⟩
              have he0_mem : e0 ∈ expsOfDeg 3 := by
                rw [mem_expsOfDeg]; unfold Exp3.deg at hdeg' hgam; unfold e0 Exp3.deg; simp only []; omega
              have he0_add : e0.add gamma = e' := by
                cases e'; cases gamma; unfold e0 Exp3.add; simp only [] at hge ⊢; congr 1 <;> omega
              symm
              calc listSum ((expsOfDeg 3).map fun e =>
                      if e.add gamma = e' then evalExp gamma x *f (p (e.add gamma) *f evalExp e x) else fzero)
                  = listSum ((expsOfDeg 3).map fun e =>
                      if e0 = e then p e' *f evalExp e' x else fzero) := by
                      apply listSum_map_congr; intro e _
                      have hiff : e.add gamma = e' ↔ e0 = e := by
                        rw [← he0_add]
                        cases e; cases e0; cases gamma; unfold Exp3.add; simp only [Exp3.mk.injEq]
                        constructor <;> (rintro ⟨h1, h2, h3⟩; exact ⟨by omega, by omega, by omega⟩)
                      by_cases h : e0 = e
                      · simp only [h, ↓reduceIte, hiff.mpr h, he0_add]
                        rw [← h, ← he0_add, evalExp_add, fmul_comm (evalExp gamma x),
                            fmul_assoc, fmul_comm (evalExp e0 x) (evalExp gamma x)]
                      · simp [h, mt hiff.mp h]
                _ = p e' *f evalExp e' x :=
                      listSum_ite_eq (expsOfDeg 3) (nodup_expsOfDeg 3) e0 he0_mem _
            · -- At least one coordinate of e' is < gamma, so p e' = 0 AND no e has e.add gamma = e'!
              have hp0 : p e' = fzero := by
                by_cases h0 : e'.e0 < gamma.e0
                · exact hvan_e0 e' hdeg' h0
                · by_cases h1 : e'.e1 < gamma.e1
                  · exact hvan_e1 e' hdeg' h1
                  · exact hvan_e2 e' hdeg' (by omega)
              rw [hp0, fzero_mul]
              symm
              calc listSum ((expsOfDeg 3).map fun e =>
                      if e.add gamma = e' then evalExp gamma x *f (p (e.add gamma) *f evalExp e x) else fzero)
                  = listSum ((expsOfDeg 3).map fun _ => (fzero : F)) := by
                      apply listSum_map_congr; intro e _
                      have hne : e.add gamma ≠ e' := by
                        intro heq
                        apply hge
                        rw [← heq]; unfold Exp3.add; simp only []; omega
                      simp [hne]
                _ = fzero := listSum_map_zero _
      _ = listSum ((expsOfDeg 3).map fun e =>
            listSum ((expsOfDeg 5).map fun e' =>
              if e.add gamma = e' then evalExp gamma x *f (p (e.add gamma) *f evalExp e x) else fzero)) :=
            listSum_map_swap _ _ _
      _ = listSum ((expsOfDeg 3).map fun e => evalExp gamma x *f (p (e.add gamma) *f evalExp e x)) := by
            apply listSum_map_congr; intro e he
            exact listSum_ite_eq (expsOfDeg 5) (nodup_expsOfDeg 5) (e.add gamma) (hmem5 e he) _
  -- Step 3: Pull back q by perm and apply motzkin_sos_dom_vanish!
  let qPerm : Exp3 → F := fun e => q (permExp perm e)
  have hqPerm_zero : ∀ e : Exp3, e.deg = 3 → qPerm e = fzero := by
    apply motzkin_sos_dom_vanish qPerm C hC
    intro y hy0 hy1 hy2
    let x := invPermPt perm y
    have hx0 : x.1 ≠ fzero := by cases perm <;> simp [x, invPermPt] <;> assumption
    have hx1 : x.2.1 ≠ fzero := by cases perm <;> simp [x, invPermPt] <;> assumption
    have hx2 : x.2.2 ≠ fzero := by cases perm <;> simp [x, invPermPt] <;> assumption
    have hperm_inv : applyPermPt perm x = y := by cases perm <;> rfl
    have hgam_ne : evalExp gamma x ≠ fzero := by
      have hpow_ne : ∀ a : F, a ≠ fzero → ∀ n : Nat, fpow a n ≠ fzero := by
        intro a ha n; induction n with
        | zero => exact OrderedField.zero_ne_one.symm
        | succ k ih =>
          intro h; rcases fmul_eq_zero_iff.mp h with h1 | h2
          · exact ih h1
          · exact ha h2
      unfold evalExp
      intro h
      rcases fmul_eq_zero_iff.mp h with h1 | h2
      · exact hpow_ne x.1 hx0 gamma.e0 h1
      · rcases fmul_eq_zero_iff.mp h2 with h2a | h2b
        · exact hpow_ne x.2.1 hx1 gamma.e1 h2a
        · exact hpow_ne x.2.2 hx2 gamma.e2 h2b
    have hgam_sq_pos : fzero <f evalExp gamma x *f evalExp gamma x := fsq_pos hgam_ne
    have hb := hbound x
    rw [hfactor x, hperm_inv] at hb
    have hsq2 : (evalExp gamma x *f evalForm 3 q x) *f (evalExp gamma x *f evalForm 3 q x) =
        (evalExp gamma x *f evalExp gamma x) *f (evalForm 3 q x *f evalForm 3 q x) := by
      calc (evalExp gamma x *f evalForm 3 q x) *f (evalExp gamma x *f evalForm 3 q x)
          = evalExp gamma x *f (evalForm 3 q x *f (evalExp gamma x *f evalForm 3 q x)) := fmul_assoc _ _ _
        _ = evalExp gamma x *f ((evalForm 3 q x *f evalExp gamma x) *f evalForm 3 q x) := by rw [← fmul_assoc (evalForm 3 q x)]
        _ = evalExp gamma x *f ((evalExp gamma x *f evalForm 3 q x) *f evalForm 3 q x) := by rw [fmul_comm (evalForm 3 q x)]
        _ = evalExp gamma x *f (evalExp gamma x *f (evalForm 3 q x *f evalForm 3 q x)) := by rw [fmul_assoc (evalExp gamma x)]
        _ = (evalExp gamma x *f evalExp gamma x) *f (evalForm 3 q x *f evalForm 3 q x) := (fmul_assoc _ _ _).symm
    rw [hsq2, ← fmul_assoc C, fmul_comm C (evalExp gamma x *f evalExp gamma x),
        fmul_assoc (evalExp gamma x *f evalExp gamma x)] at hb
    have hcancel := fmul_le_mul_of_nonneg_left hb (fle_of_lt (finv_pos hgam_sq_pos))
    rw [← fmul_assoc, finv_mul_cancel (flt_ne' hgam_sq_pos), fone_mul,
        ← fmul_assoc, finv_mul_cancel (flt_ne' hgam_sq_pos), fone_mul] at hcancel
    rw [evalForm3_perm perm q y]
    exact hcancel
  -- Conclude p e = 0 for all e with e.deg = 5!
  intro e hdeg
  by_cases hge : gamma.e0 ≤ e.e0 ∧ gamma.e1 ≤ e.e1 ∧ gamma.e2 ≤ e.e2
  · let e0 : Exp3 := ⟨e.e0 - gamma.e0, e.e1 - gamma.e1, e.e2 - gamma.e2⟩
    have he0_deg : e0.deg = 3 := by unfold Exp3.deg at hdeg hgam; unfold e0 Exp3.deg; simp only []; omega
    have he0_add : e0.add gamma = e := by
      cases e; cases gamma; unfold e0 Exp3.add; simp only [] at hge ⊢; congr 1 <;> omega
    have hpinv : permExp perm (invPermExp perm e0) = e0 := by
      cases perm <;> cases e0 <;> rfl
    have hinv_deg : (invPermExp perm e0).deg = 3 := by
      unfold Exp3.deg at he0_deg; cases perm <;> unfold invPermExp Exp3.deg <;> simp only [] <;> omega
    have hq0 := hqPerm_zero (invPermExp perm e0) hinv_deg
    change p ((permExp perm (invPermExp perm e0)).add gamma) = fzero at hq0
    rw [hpinv, he0_add] at hq0
    exact hq0
  · by_cases h0 : e.e0 < gamma.e0
    · exact hvan_e0 e hdeg h0
    · by_cases h1 : e.e1 < gamma.e1
      · exact hvan_e1 e hdeg h1
      · exact hvan_e2 e hdeg (by omega)

/-! ## Section 6: All Ten Exact Intermediate-Step Separations in Example 3.2 -/

/-- The diagonal Gram matrix E_{a,a} + E_{b,b} + E_{j,j} - 3 E_{c,c} for a Motzkin witness. -/
def witnessGram (a b j c : Fin 21) : Sym21 F where
  entry := fun s t =>
    if s = t then
      (if s = a then fone else fzero) +f
      (if s = b then fone else fzero) +f
      (if s = j then fone else fzero) -f
      (if s = c then fofNat 3 else fzero)
    else fzero
  symm := fun s t => by
    by_cases h : s = t
    · subst h; rfl
    · have h' : t ≠ s := fun heq => h heq.symm
      simp [h, h']

/-- The explicit ternary decic witness form f = m_a^2 + m_b^2 + m_j^2 - 3 m_c^2. -/
def witnessForm (a b j c : Fin 21) : Exp3 → F :=
  gramMap (witnessGram a b j c)

theorem quadForm_witnessGram (a b j c : Fin 21) (z : Fin 21 → F) :
    quadForm (witnessGram a b j c) z =
    z a *f z a +f z b *f z b +f z j *f z j -f fofNat 3 *f (z c *f z c) := by
  have hdiag : ∀ w : Fin 21 → F,
      sumFin21 (fun s => sumFin21 (fun t => (if s = t then w s else fzero) *f (z s *f z t))) =
      sumFin21 (fun s => w s *f (z s *f z s)) := by
    intro w
    apply sumFin21_congr; intro s
    calc sumFin21 (fun t => (if s = t then w s else fzero) *f (z s *f z t))
        = sumFin21 (fun t => if s = t then w s *f (z s *f z s) else fzero) := by
            apply sumFin21_congr; intro t
            by_cases h : s = t
            · simp [h]
            · simp [h, fzero_mul]
      _ = w s *f (z s *f z s) := sumFin21_ite_eq s _
  unfold quadForm witnessGram
  simp only []
  rw [hdiag]
  have hterm : ∀ k : Fin 21, ∀ coeff : F,
      sumFin21 (fun s => (if s = k then coeff else fzero) *f (z s *f z s)) =
      coeff *f (z k *f z k) := by
    intro k coeff
    calc sumFin21 (fun s => (if s = k then coeff else fzero) *f (z s *f z s))
        = sumFin21 (fun s => if k = s then coeff *f (z k *f z k) else fzero) := by
            apply sumFin21_congr; intro s
            by_cases h : k = s
            · simp [h]
            · have h' : s ≠ k := fun heq => h heq.symm
              simp [h, h', fzero_mul]
      _ = coeff *f (z k *f z k) := sumFin21_ite_eq k _
  calc sumFin21 (fun s =>
          ((if s = a then fone else fzero) +f (if s = b then fone else fzero) +f
           (if s = j then fone else fzero) -f (if s = c then fofNat 3 else fzero)) *f (z s *f z s))
      = sumFin21 (fun s =>
          ((if s = a then fone else fzero) *f (z s *f z s) +f
           (if s = b then fone else fzero) *f (z s *f z s)) +f
          ((if s = j then fone else fzero) *f (z s *f z s) +f
           (-f (if s = c then fofNat 3 else fzero)) *f (z s *f z s))) := by
          apply sumFin21_congr; intro s
          unfold fsub
          rw [fright_distrib, fright_distrib, fright_distrib, fadd_assoc]
    _ = (fone *f (z a *f z a) +f fone *f (z b *f z b)) +f
        (fone *f (z j *f z j) +f (-f (fofNat 3 *f (z c *f z c)))) := by
          rw [sumFin21_add, sumFin21_add, sumFin21_add, hterm a fone, hterm b fone, hterm j fone]
          congr 2
          calc sumFin21 (fun s => (-f (if s = c then fofNat 3 else fzero)) *f (z s *f z s))
              = sumFin21 (fun s => (if s = c then -f (fofNat 3) else fzero) *f (z s *f z s)) := by
                  apply sumFin21_congr; intro s
                  by_cases h : s = c
                  · simp [h]
                  · simp [h, fneg_zero]
            _ = (-f (fofNat 3)) *f (z c *f z c) := hterm c (-f (fofNat 3))
            _ = -f (fofNat 3 *f (z c *f z c)) := fneg_mul _ _
    _ = z a *f z a +f z b *f z b +f z j *f z j -f fofNat 3 *f (z c *f z c) := by
          rw [fone_mul, fone_mul, fone_mul]
          unfold fsub
          rw [← fadd_assoc]

/-- Helper for evaluating the monomial Z_a Z_b Z_j via evalMonom21. -/
private theorem foldl_mul_ite (l : List (Fin 21)) (hnodup : l.Nodup)
    (e : Fin 21 → Nat) (z : Fin 21 → F) (init : F) :
    l.foldl (fun acc k => acc *f fpow (z k) (e k)) init =
    init *f l.foldl (fun acc k => acc *f fpow (z k) (e k)) fone := by
  induction l generalizing init with
  | nil => simp [fmul_one]
  | cons a as ih =>
    rw [List.nodup_cons] at hnodup
    simp only [List.foldl_cons]
    rw [ih hnodup.2 (init *f fpow (z a) (e a)), ih hnodup.2 (fone *f fpow (z a) (e a)),
        fone_mul, fmul_assoc]

private theorem evalMonom21_triple (a b j : Fin 21) (hab : a ≠ b) (haj : a ≠ j) (hbj : b ≠ j)
    (z : Fin 21 → F) :
    evalMonom21 (fun k => (if k = a then 1 else 0) + (if k = b then 1 else 0) + (if k = j then 1 else 0)) z =
    z a *f z b *f z j := by
  have hgen : ∀ l : List (Fin 21), l.Nodup →
      l.foldl (fun acc k => acc *f fpow (z k) ((if k = a then 1 else 0) + (if k = b then 1 else 0) + (if k = j then 1 else 0))) fone =
      (if a ∈ l then z a else fone) *f (if b ∈ l then z b else fone) *f (if j ∈ l then z j else fone) := by
    intro l hl
    induction l with
    | nil => simp [fone_mul]
    | cons u us ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldl_cons]
      rw [foldl_mul_ite us hl.2 _ z, ih hl.2, fone_mul]
      by_cases hua : u = a
      · subst hua
        have hub : u ≠ b := hab
        have hbu : b ≠ u := hab.symm
        have huj : u ≠ j := haj
        have hju : j ≠ u := haj.symm
        have hnot_u : u ∉ us := hl.1
        simp only [↓reduceIte, hub, hbu, huj, hju, List.mem_cons, true_or, hnot_u, false_or,
                   Nat.add_zero, fpow, fone_mul, fmul_one]
        rw [fmul_assoc]
      · by_cases hub : u = b
        · subst hub
          have hau : a ≠ u := Ne.symm hua
          have huj : u ≠ j := hbj
          have hju : j ≠ u := hbj.symm
          have hnot_u : u ∉ us := hl.1
          simp only [hua, hau, ↓reduceIte, huj, hju, List.mem_cons, true_or, hnot_u, false_or,
                     Nat.zero_add, Nat.add_zero, fpow, fone_mul, fmul_one]
          rw [← fmul_assoc, fmul_comm (z u), fmul_assoc]
        · by_cases huj : u = j
          · subst huj
            have hau : a ≠ u := Ne.symm hua
            have hbu : b ≠ u := Ne.symm hub
            have hnot_u : u ∉ us := hl.1
            simp only [hua, hau, hub, hbu, ↓reduceIte, List.mem_cons, true_or, hnot_u, false_or,
                       Nat.zero_add, fpow, fone_mul, fmul_one]
            rw [fmul_comm (z u)]
          · have hau : a ≠ u := Ne.symm hua
            have hbu : b ≠ u := Ne.symm hub
            have hju : j ≠ u := Ne.symm huj
            simp only [hua, hau, hub, hbu, huj, hju, ↓reduceIte, List.mem_cons, false_or, Nat.add_zero, fpow, fone_mul]
  unfold evalMonom21
  rw [hgen (List.finRange 21) (List.nodup_finRange 21)]
  simp [List.mem_finRange]

private theorem evalMonom21_cube (c : Fin 21) (z : Fin 21 → F) :
    evalMonom21 (fun k => if k = c then 3 else 0) z = fpow (z c) 3 := by
  have hgen : ∀ l : List (Fin 21), l.Nodup →
      l.foldl (fun acc k => acc *f fpow (z k) (if k = c then 3 else 0)) fone =
      if c ∈ l then fpow (z c) 3 else fone := by
    intro l hl
    induction l with
    | nil => simp
    | cons u us ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldl_cons]
      rw [foldl_mul_ite us hl.2 _ z, ih hl.2, fone_mul]
      by_cases huc : u = c
      · subst huc
        simp [hl.1, fmul_one]
      · have hcu : c ≠ u := Ne.symm huc
        simp [huc, hcu, fpow, fone_mul]
  unfold evalMonom21
  rw [hgen (List.finRange 21) (List.nodup_finRange 21)]
  simp [List.mem_finRange]

private theorem hIdx_ge5_check :
    (List.finRange 19).all (fun i => !(5 ≤ i.val) || (hIdx i == i.val + 2)) = true := by decide

private theorem hIdx_ge5 (i : Fin 19) (hi : 5 ≤ i.val) : hIdx i = i.val + 2 := by
  have hall := hIdx_ge5_check
  rw [List.all_eq_true] at hall
  have h := hall i (List.mem_finRange i)
  simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, beq_iff_eq] at h
  rcases h with hnot | heq
  · exact False.elim (hnot hi)
  · exact heq

/-- Generic Membership Theorem: every valid Motzkin witness lies in C_{j-2}. -/
theorem witness_in_cone (a b j c : Fin 21)
    (hj11 : 11 ≤ j.val)
    (ha : a.val < j.val) (hb : b.val < j.val) (hc : c.val < j.val)
    (hab : a ≠ b)
    (hrel : (alpha a).add ((alpha b).add (alpha j)) = (alpha c).add ((alpha c).add (alpha c))) :
    inCone ⟨j.val - 2, by omega⟩ (witnessForm (F := F) a b j c) := by
  have haj : a ≠ j := fun h => by subst h; omega
  have hbj : b ≠ j := fun h => by subst h; omega
  refine ⟨witnessGram a b j c, rfl, fun z hz => ?_⟩
  rw [quadForm_witnessGram]
  apply am_gm_3_sq
  -- Construct the homogeneous cubic P(Z) = Z_a Z_b Z_j - Z_c^3
  let e1 : Fin 21 → Nat := fun k => (if k = a then 1 else 0) + (if k = b then 1 else 0) + (if k = j then 1 else 0)
  let e2 : Fin 21 → Nat := fun k => if k = c then 3 else 0
  have hfold_add : ∀ l : List (Fin 21), ∀ f1 f2 : Fin 21 → Nat, ∀ init : Nat,
      l.foldl (fun acc k => acc + (f1 k + f2 k)) init =
      l.foldl (fun acc k => acc + f1 k) init + l.foldl (fun acc k => acc + f2 k) 0 := by
    intro l f1 f2
    induction l with
    | nil => intro init; simp
    | cons u us ih =>
      intro init
      simp only [List.foldl_cons]
      rw [ih (init + (f1 u + f2 u))]
      have hshift : ∀ m : List (Fin 21), ∀ g : Fin 21 → Nat, ∀ s1 s2 : Nat,
          m.foldl (fun acc k => acc + g k) (s1 + s2) = s1 + m.foldl (fun acc k => acc + g k) s2 := by
        intro m g
        induction m with
        | nil => intro s1 s2; rfl
        | cons v vs ihv =>
          intro s1 s2; simp only [List.foldl_cons, Nat.add_assoc]; exact ihv s1 (s2 + g v)
      have h1 := hshift us f1 (init + f1 u) (f2 u)
      have h2 := hshift us f1 (init + f1 u) 0
      have h3 := hshift us f2 (f2 u) 0
      have h4 : init + (f1 u + f2 u) = (init + f1 u) + f2 u := by omega
      have h5 : 0 + f2 u = f2 u := Nat.zero_add _
      have h6 : f2 u = f2 u + 0 := (Nat.add_zero _).symm
      rw [h4, h1, h5, h6, h3]
      have h7 : (init + f1 u) = (init + f1 u) + 0 := (Nat.add_zero _).symm
      rw [h7, h2]
      have h8 := hshift us f1 (f2 u) 0
      have h9 : f2 u = f2 u + 0 := (Nat.add_zero _).symm
      rw [h9, h8]
      omega
  have hfold_ite : ∀ l : List (Fin 21), l.Nodup → ∀ u : Fin 21, ∀ v : Nat,
      l.foldl (fun acc k => acc + (if k = u then v else 0)) 0 = if u ∈ l then v else 0 := by
    intro l hl u v
    have hshift : ∀ m : List (Fin 21), ∀ g : Fin 21 → Nat, ∀ s : Nat,
        m.foldl (fun acc k => acc + g k) s = s + m.foldl (fun acc k => acc + g k) 0 := by
      intro m g
      induction m with
      | nil => intro s; simp
      | cons w ws ihw =>
        intro s; simp only [List.foldl_cons]
        rw [ihw (s + g w), ihw (0 + g w)]; omega
    induction l with
    | nil => simp
    | cons w ws ih =>
      rw [List.nodup_cons] at hl
      simp only [List.foldl_cons]
      rw [hshift ws _ (0 + if w = u then v else 0), ih hl.2]
      by_cases hwu : w = u
      · subst hwu; simp [hl.1]
      · simp [hwu, Ne.symm hwu]
  have he1_deg : (List.finRange 21).foldl (fun acc k => acc + e1 k) 0 = 3 := by
    unfold e1
    rw [hfold_add, hfold_add,
        hfold_ite _ (List.nodup_finRange 21) a 1,
        hfold_ite _ (List.nodup_finRange 21) b 1,
        hfold_ite _ (List.nodup_finRange 21) j 1]
    simp [List.mem_finRange]
  have he2_deg : (List.finRange 21).foldl (fun acc k => acc + e2 k) 0 = 3 := by
    unfold e2
    rw [hfold_ite _ (List.nodup_finRange 21) c 3]
    simp [List.mem_finRange]
  let P : HomPoly21 F :=
    { deg := 3
      terms := [(fone, e1), (-f fone, e2)]
      hom := fun p hp => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl
        · exact he1_deg
        · exact he2_deg }
  have hPeval : ∀ w : Fin 21 → F, evalHomPoly21 P w = w a *f w b *f w j -f fpow (w c) 3 := by
    intro w
    unfold evalHomPoly21 P
    simp only [List.map, listSum, fadd_zero, fone_mul, fneg_mul]
    rw [evalMonom21_triple a b j hab haj hbj w, evalMonom21_cube c w]
    rfl
  have hPvan : ∀ w : Fin 21 → F, inH ⟨j.val - 2, by omega⟩ w → evalHomPoly21 P w = fzero := by
    intro w hw
    rw [hPeval]
    have hhidx : hIdx ⟨j.val - 2, by omega⟩ = j.val := by
      have h := hIdx_ge5 ⟨j.val - 2, by omega⟩ (by show 5 ≤ j.val - 2; omega)
      simp only [] at h; omega
    rcases hw with ⟨x, hx⟩
    rw [hhidx] at hx
    rw [hx a (by omega), hx b (by omega), hx j (Nat.le_refl _), hx c (by omega)]
    have hlhs : evalExp (alpha a) x *f evalExp (alpha b) x *f evalExp (alpha j) x =
        evalExp ((alpha a).add ((alpha b).add (alpha j))) x := by
      rw [evalExp_add, evalExp_add, fmul_assoc]
    have hrhs : fpow (evalExp (alpha c) x) 3 =
        evalExp ((alpha c).add ((alpha c).add (alpha c))) x := by
      rw [fpow_three, evalExp_add, evalExp_add, fmul_assoc]
    rw [hlhs, hrhs, hrel, fsub_self]
  have hPz := hz P hPvan
  rw [hPeval] at hPz
  have hadd : (z a *f z b *f z j -f fpow (z c) 3) +f fpow (z c) 3 = fzero +f fpow (z c) 3 :=
    congrArg (fun u => u +f fpow (z c) 3) hPz
  rw [fsub_add_cancel, fzero_add] at hadd
  exact hadd

/-- Generic Non-Membership Theorem: every valid Motzkin witness fails to lie in C_{j-3}. -/
theorem witness_not_in_prev_cone (a b j c : Fin 21) (perm : CoordPerm) (gamma : Exp3)
    (hj11 : 11 ≤ j.val)
    (ha : a.val < j.val) (hb : b.val < j.val) (hc : c.val < j.val)
    (hgam : gamma.deg = 2)
    (hmotz_eq : ∀ x : F × F × F,
      evalForm 10 (witnessForm a b j c) x =
        (evalExp gamma x *f evalExp gamma x) *f motzkinEval (applyPermPt perm x)) :
    ¬ inCone ⟨j.val - 3, by omega⟩ (witnessForm (F := F) a b j c) := by
  intro hmem
  rcases hmem with ⟨A, hA, hApsd⟩
  -- Apply ldl_eliminate at split index j:
  have hfree : ∀ x : F × F × F, ∀ z : Fin 21 → F,
      (∀ k : Fin 21, k.val < j.val → z k = evalExp (alpha k) x) → fzero ≤f quadForm A z := by
    intro x z hz
    apply hApsd z
    apply inV_of_inH
    refine ⟨x, ?_⟩
    have hhidx : hIdx ⟨j.val - 3, by omega⟩ = j.val - 1 := by
      have h := hIdx_ge5 ⟨j.val - 3, by omega⟩ (by show 5 ≤ j.val - 3; omega)
      simp only [] at h; omega
    rw [hhidx]
    intro k hk
    exact hz k (by omega)
  obtain ⟨terms, G, hpos, hsuppG, hdecomp, hGpsd⟩ := ldl_eliminate j.val (by omega) A hfree
  -- Show every rank-1 term (c_r, v_r) in terms has dot21 v_r (monomVec x) = 0 for all x!
  have hterms_zero : ∀ x : F × F × F,
      listSum (terms.map fun t => t.1 *f (dot21 t.2 (monomVec x) *f dot21 t.2 (monomVec x))) = fzero := by
    have hcoeff_zero : ∀ t ∈ terms, ∀ s : Fin 21, t.2 s = fzero := by
      intro t ht
      have hc_pos : fzero <f t.1 := hpos t ht
      -- Define degree-5 form p_t corresponding to v = t.2
      let pt : Exp3 → F := fun e => sumFin21 (fun k => if alpha k = e then t.2 k else fzero)
      have hpt_eval : ∀ x : F × F × F, evalForm 5 pt x = dot21 t.2 (monomVec x) := by
        intro x
        unfold evalForm pt dot21 monomVec
        calc listSum ((expsOfDeg 5).map fun e =>
                (sumFin21 fun k => if alpha k = e then t.2 k else fzero) *f evalExp e x)
            = listSum ((expsOfDeg 5).map fun e =>
                sumFin21 fun k => (if alpha k = e then t.2 k else fzero) *f evalExp e x) := by
                apply listSum_map_congr; intro e _; rw [sumFin21_mul_right]
          _ = sumFin21 fun k => listSum ((expsOfDeg 5).map fun e =>
                (if alpha k = e then t.2 k else fzero) *f evalExp e x) := listSum_map_swap _ _ _
          _ = sumFin21 fun k => t.2 k *f evalExp (alpha k) x := by
                apply sumFin21_congr; intro k
                have hmem5 : alpha k ∈ expsOfDeg 5 := mem_expsOfDeg.mpr (alpha_deg k)
                calc listSum ((expsOfDeg 5).map fun e =>
                        (if alpha k = e then t.2 k else fzero) *f evalExp e x)
                    = listSum ((expsOfDeg 5).map fun e =>
                        if alpha k = e then t.2 k *f evalExp (alpha k) x else fzero) := by
                        apply listSum_map_congr; intro e _
                        by_cases h : alpha k = e
                        · simp [h]
                        · simp [h, fzero_mul]
                  _ = t.2 k *f evalExp (alpha k) x :=
                        listSum_ite_eq (expsOfDeg 5) (nodup_expsOfDeg 5) _ hmem5 _
      have hpt_zero : ∀ e : Exp3, e.deg = 5 → pt e = fzero := by
        apply shifted_motzkin_sos_dom_vanish pt gamma hgam perm (finv t.1) (fle_of_lt (finv_pos hc_pos))
        intro x
        rw [hpt_eval x]
        have hterm_le : t.1 *f (dot21 t.2 (monomVec x) *f dot21 t.2 (monomVec x)) ≤f
            quadForm A (monomVec x) := by
          rw [hdecomp (monomVec x)]
          have hnn_terms : ∀ a ∈ terms.map (fun u => u.1 *f (dot21 u.2 (monomVec x) *f dot21 u.2 (monomVec x))), fzero ≤f a := by
            intro a ha
            rw [List.mem_map] at ha
            rcases ha with ⟨u, hu, rfl⟩
            exact fmul_nonneg (fle_of_lt (hpos u hu)) (fsq_nonneg _)
          have hmem_a : t.1 *f (dot21 t.2 (monomVec x) *f dot21 t.2 (monomVec x)) ∈
              terms.map (fun u => u.1 *f (dot21 u.2 (monomVec x) *f dot21 u.2 (monomVec x))) :=
            List.mem_map.mpr ⟨t, ht, rfl⟩
          have h1 := listSum_le_mem hnn_terms hmem_a
          have h2 := fadd_le_add_left (hGpsd x)
            (listSum (terms.map (fun u => u.1 *f (dot21 u.2 (monomVec x) *f dot21 u.2 (monomVec x)))))
          rw [fadd_zero] at h2
          exact fle_trans h1 h2
        rw [← evalForm_gramMap A x, hA, hmotz_eq x] at hterm_le
        have hmul := fmul_le_mul_of_nonneg_left hterm_le (fle_of_lt (finv_pos hc_pos))
        rw [← fmul_assoc, finv_mul_cancel (flt_ne' hc_pos), fone_mul] at hmul
        exact hmul
      intro s
      have hs := hpt_zero (alpha s) (alpha_deg s)
      have hpt_s : pt (alpha s) = t.2 s := by
        show sumFin21 (fun k => if alpha k = alpha s then t.2 k else fzero) = t.2 s
        calc sumFin21 (fun k => if alpha k = alpha s then t.2 k else fzero)
            = sumFin21 (fun k => if s = k then t.2 s else fzero) := by
                apply sumFin21_congr; intro k
                by_cases h : s = k
                · simp [h]
                · have hne : alpha k ≠ alpha s := fun heq => h (alpha_inj heq).symm
                  simp [h, hne]
          _ = t.2 s := sumFin21_ite_eq s _
      rw [← hpt_s]; exact hs
    intro x
    calc listSum (terms.map fun t => t.1 *f (dot21 t.2 (monomVec x) *f dot21 t.2 (monomVec x)))
        = listSum (terms.map fun _ => (fzero : F)) := by
            apply listSum_map_congr; intro t ht
            have hdot : dot21 t.2 (monomVec x) = fzero := by
              unfold dot21
              calc sumFin21 (fun s => t.2 s *f monomVec x s)
                  = sumFin21 (fun _ => (fzero : F)) := by
                      apply sumFin21_congr; intro s; rw [hcoeff_zero t ht s, fzero_mul]
                _ = fzero := sumFin21_zero
            rw [hdot, fzero_mul, fmul_zero]
      _ = fzero := listSum_map_zero _
  -- Therefore evalForm 10 (witnessForm a b j c) x = evalForm 10 (gramMap G) x for all x!
  have hdiff_zero : ∀ x : F × F × F,
      evalForm 10 (fun e => witnessForm a b j c e -f gramMap G e) x = fzero := by
    intro x
    have hsub_eval : evalForm 10 (fun e => witnessForm a b j c e -f gramMap G e) x =
        evalForm 10 (witnessForm a b j c) x -f evalForm 10 (gramMap G) x := by
      unfold evalForm
      have hneg_sum : ∀ l : List Exp3, ∀ g : Exp3 → F,
          listSum (l.map fun e => (-f g e) *f evalExp e x) = -f listSum (l.map fun e => g e *f evalExp e x) := by
        intro l g
        induction l with
        | nil => exact fneg_zero.symm
        | cons u us ih =>
          simp only [List.map, listSum]
          rw [fneg_mul, fneg_add, ih]
      calc listSum ((expsOfDeg 10).map fun e => (witnessForm a b j c e -f gramMap G e) *f evalExp e x)
          = listSum ((expsOfDeg 10).map fun e =>
              witnessForm a b j c e *f evalExp e x +f (-f gramMap G e) *f evalExp e x) := by
              apply listSum_map_congr; intro e _; unfold fsub; rw [fright_distrib]
        _ = listSum ((expsOfDeg 10).map fun e => witnessForm a b j c e *f evalExp e x) +f
            listSum ((expsOfDeg 10).map fun e => (-f gramMap G e) *f evalExp e x) := listSum_map_add _ _ _
        _ = listSum ((expsOfDeg 10).map fun e => witnessForm a b j c e *f evalExp e x) -f
            listSum ((expsOfDeg 10).map fun e => gramMap G e *f evalExp e x) := by
              rw [hneg_sum]; rfl
    rw [hsub_eval, ← hA, evalForm_gramMap A x, evalForm_gramMap G x,
        hdecomp (monomVec x), hterms_zero x, fzero_add, fsub_self]
  -- Extract coefficient at 2 * alpha j:
  have h2j_deg : ((alpha j).add (alpha j)).deg = 10 := by
    unfold Exp3.deg Exp3.add; have hj := alpha_deg j; unfold Exp3.deg at hj; simp only []; omega
  have hcoeff_eq := form_zero_of_eval_zero 10 _ hdiff_zero ((alpha j).add (alpha j)) h2j_deg
  -- Compute gramMap G (2 * alpha j) = 0 (since G is supported below j!)
  have hG_coeff : gramMap G ((alpha j).add (alpha j)) = fzero := by
    unfold gramMap
    calc sumFin21 (fun s => sumFin21 (fun t =>
            if (alpha s).add (alpha t) = (alpha j).add (alpha j) then G.entry s t else fzero))
        = sumFin21 (fun _ => (fzero : F)) := by
            apply sumFin21_congr; intro s
            calc sumFin21 (fun t =>
                    if (alpha s).add (alpha t) = (alpha j).add (alpha j) then G.entry s t else fzero)
                = sumFin21 (fun _ => (fzero : F)) := by
                    apply sumFin21_congr; intro t
                    by_cases hst : s.val < j.val ∧ t.val < j.val
                    · have hne := alpha_pair_ne_double hst.1 hst.2
                      simp [hne]
                    · have h0 : G.entry s t = fzero := hsuppG s t (by omega)
                      simp [h0]
              _ = fzero := sumFin21_zero
      _ = fzero := sumFin21_zero
  -- Compute witnessForm a b j c (2 * alpha j) = fone!
  have hf_coeff : witnessForm a b j c ((alpha j).add (alpha j)) = (fone : F) := by
    unfold witnessForm gramMap witnessGram
    simp only []
    have hdiag_g : ∀ w : Fin 21 → F,
        sumFin21 (fun s => sumFin21 (fun t =>
          if (alpha s).add (alpha t) = (alpha j).add (alpha j) then (if s = t then w s else fzero) else fzero)) =
        w j := by
      intro w
      calc sumFin21 (fun s => sumFin21 (fun t =>
              if (alpha s).add (alpha t) = (alpha j).add (alpha j) then (if s = t then w s else fzero) else fzero))
          = sumFin21 (fun s => if j = s then w j else fzero) := by
              apply sumFin21_congr; intro s
              by_cases hs : j = s
              · subst hs
                simp only [↓reduceIte]
                calc sumFin21 (fun t =>
                        if (alpha j).add (alpha t) = (alpha j).add (alpha j) then (if j = t then w j else fzero) else fzero)
                    = sumFin21 (fun t => if j = t then w j else fzero) := by
                        apply sumFin21_congr; intro t
                        by_cases ht : j = t
                        · simp [ht]
                        · simp [ht]
                  _ = w j := sumFin21_ite_eq j _
              · simp only [hs, ↓reduceIte]
                calc sumFin21 (fun t =>
                        if (alpha s).add (alpha t) = (alpha j).add (alpha j) then (if s = t then w s else fzero) else fzero)
                    = sumFin21 (fun _ => (fzero : F)) := by
                        apply sumFin21_congr; intro t
                        by_cases hst : s = t
                        · subst hst
                          have hne : (alpha s).add (alpha s) ≠ (alpha j).add (alpha j) := by
                            intro heq
                            have hsj : alpha s = alpha j := by
                              cases ha1 : alpha s; cases ha2 : alpha j
                              rw [ha1, ha2] at heq; unfold Exp3.add at heq
                              simp only [Exp3.mk.injEq] at heq ⊢; omega
                            exact hs (alpha_inj hsj).symm
                          simp [hne]
                        · simp [hst]
                  _ = fzero := sumFin21_zero
        _ = w j := sumFin21_ite_eq j _
    rw [hdiag_g]
    have hja : j ≠ a := fun h => by subst h; omega
    have hjb : j ≠ b := fun h => by subst h; omega
    have hjc : j ≠ c := fun h => by subst h; omega
    simp [hja, hjb, hjc, fzero_add, fsub_zero]
  -- Contradiction: fone - fzero = fzero!
  rw [hf_coeff, hG_coeff, fsub_zero] at hcoeff_eq
  exact OrderedField.zero_ne_one hcoeff_eq.symm

/-- Helper to check the Motzkin-multiple evaluation identity from the 4 exponent equations. -/
private theorem witnessForm_eq_shifted_motzkin (a b j c : Fin 21) (perm : CoordPerm) (gamma : Exp3)
    (he_a : (alpha a).add (alpha a) = (gamma.add gamma).add (permExp perm ⟨4, 2, 0⟩) ∨
            (alpha a).add (alpha a) = (gamma.add gamma).add (permExp perm ⟨2, 4, 0⟩) ∨
            (alpha a).add (alpha a) = (gamma.add gamma).add (permExp perm ⟨0, 0, 6⟩))
    (he_c : (alpha c).add (alpha c) = (gamma.add gamma).add (permExp perm ⟨2, 2, 2⟩))
    (hsum_eq : ∀ x : F × F × F,
      evalExp ((alpha a).add (alpha a)) x +f evalExp ((alpha b).add (alpha b)) x +f evalExp ((alpha j).add (alpha j)) x =
      (evalExp gamma x *f evalExp gamma x) *f
        (evalExp ⟨4, 2, 0⟩ (applyPermPt perm x) +f evalExp ⟨2, 4, 0⟩ (applyPermPt perm x) +f evalExp ⟨0, 0, 6⟩ (applyPermPt perm x))) :
    ∀ x : F × F × F,
      evalForm 10 (witnessForm a b j c) x =
        (evalExp gamma x *f evalExp gamma x) *f motzkinEval (applyPermPt perm x) := by
  intro x
  unfold witnessForm
  rw [evalForm_gramMap, quadForm_witnessGram]
  unfold monomVec motzkinEval
  rw [← evalExp_add (alpha a), ← evalExp_add (alpha b), ← evalExp_add (alpha j), ← evalExp_add (alpha c)]
  rw [hsum_eq x, he_c, evalExp_add, evalExp_add, evalExp_permExp, fmul_sub]
  congr 1
  rw [fmul_comm (fofNat 3), fmul_assoc, fmul_comm (evalExp ⟨2, 2, 2⟩ _) (fofNat 3)]

/-- Fast exponent-level helper to prove `hsum_eq` for any permutation of the 3 Motzkin outer terms. -/
private theorem outer_sum_eq_of_match (a b j : Fin 21) (perm : CoordPerm) (gamma : Exp3)
    (h1 : (alpha a).add (alpha a) = (gamma.add gamma).add (permExp perm ⟨4, 2, 0⟩) ∧
          (alpha b).add (alpha b) = (gamma.add gamma).add (permExp perm ⟨2, 4, 0⟩) ∧
          (alpha j).add (alpha j) = (gamma.add gamma).add (permExp perm ⟨0, 0, 6⟩) ∨
          (alpha a).add (alpha a) = (gamma.add gamma).add (permExp perm ⟨0, 0, 6⟩) ∧
          (alpha b).add (alpha b) = (gamma.add gamma).add (permExp perm ⟨4, 2, 0⟩) ∧
          (alpha j).add (alpha j) = (gamma.add gamma).add (permExp perm ⟨2, 4, 0⟩)) :
    ∀ x : F × F × F,
      evalExp ((alpha a).add (alpha a)) x +f evalExp ((alpha b).add (alpha b)) x +f evalExp ((alpha j).add (alpha j)) x =
      (evalExp gamma x *f evalExp gamma x) *f
        (evalExp ⟨4, 2, 0⟩ (applyPermPt perm x) +f evalExp ⟨2, 4, 0⟩ (applyPermPt perm x) +f evalExp ⟨0, 0, 6⟩ (applyPermPt perm x)) := by
  intro x
  rcases h1 with ⟨ha, hb, hj⟩ | ⟨ha, hb, hj⟩
  · rw [ha, hb, hj, evalExp_add (gamma.add gamma), evalExp_add (gamma.add gamma),
        evalExp_add (gamma.add gamma), evalExp_add gamma gamma,
        evalExp_permExp, evalExp_permExp, evalExp_permExp, fleft_distrib, fleft_distrib]
  · rw [ha, hb, hj, evalExp_add (gamma.add gamma), evalExp_add (gamma.add gamma),
        evalExp_add (gamma.add gamma), evalExp_add gamma gamma,
        evalExp_permExp, evalExp_permExp, evalExp_permExp, fleft_distrib, fleft_distrib]
    rw [fadd_assoc, fadd_comm (evalExp gamma x *f evalExp gamma x *f evalExp ⟨0, 0, 6⟩ (applyPermPt perm x))]

/-- Packaged witness theorem: separates C_{j-3} < C_{j-2} cleanly from decide-checked exponent data. -/
theorem witness_separates (a b j c : Fin 21) (perm : CoordPerm) (gamma : Exp3)
    (hj11 : 11 ≤ j.val)
    (ha : a.val < j.val) (hb : b.val < j.val) (hc : c.val < j.val)
    (hab : a ≠ b) (hgam : gamma.deg = 2)
    (hrel : (alpha a).add ((alpha b).add (alpha j)) = (alpha c).add ((alpha c).add (alpha c)))
    (hc_eq : (alpha c).add (alpha c) = (gamma.add gamma).add (permExp perm ⟨2, 2, 2⟩))
    (hmatch : (alpha a).add (alpha a) = (gamma.add gamma).add (permExp perm ⟨4, 2, 0⟩) ∧
              (alpha b).add (alpha b) = (gamma.add gamma).add (permExp perm ⟨2, 4, 0⟩) ∧
              (alpha j).add (alpha j) = (gamma.add gamma).add (permExp perm ⟨0, 0, 6⟩) ∨
              (alpha a).add (alpha a) = (gamma.add gamma).add (permExp perm ⟨0, 0, 6⟩) ∧
              (alpha b).add (alpha b) = (gamma.add gamma).add (permExp perm ⟨4, 2, 0⟩) ∧
              (alpha j).add (alpha j) = (gamma.add gamma).add (permExp perm ⟨2, 4, 0⟩)) :
    inCone ⟨j.val - 2, by omega⟩ (witnessForm (F := F) a b j c) ∧
    ¬ inCone ⟨j.val - 3, by omega⟩ (witnessForm (F := F) a b j c) := by
  refine ⟨witness_in_cone a b j c hj11 ha hb hc hab hrel, ?_⟩
  apply witness_not_in_prev_cone a b j c perm gamma hj11 ha hb hc hgam
  apply witnessForm_eq_shifted_motzkin a b j c perm gamma
  · rcases hmatch with ⟨h1, _, _⟩ | ⟨h1, _, _⟩
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)
  · exact hc_eq
  · exact outer_sum_eq_of_match a b j perm gamma hmatch

/-! ### The Ten Concrete Intermediate-Step Separations in Example 3.2 -/

/-- Strict separation C_8 < C_9 via f_11 = X0^4 M_1(X) = m_3^2 + m_6^2 + m_11^2 - 3 m_7^2. -/
theorem strict_C8_C9 :
    ∃ f : Exp3 → F, inCone ⟨9, by omega⟩ f ∧ ¬ inCone ⟨8, by omega⟩ f :=
  ⟨witnessForm ⟨3, by omega⟩ ⟨6, by omega⟩ ⟨11, by omega⟩ ⟨7, by omega⟩,
   witness_separates ⟨3, by omega⟩ ⟨6, by omega⟩ ⟨11, by omega⟩ ⟨7, by omega⟩ .p021 ⟨2, 0, 0⟩
     (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (Or.inr ⟨rfl, rfl, rfl⟩)⟩

/-- Strict separation C_9 < C_10 via f_12 = X0^2 X1^2 M_1(X) = m_4^2 + m_7^2 + m_12^2 - 3 m_8^2. -/
theorem strict_C9_C10 :
    ∃ f : Exp3 → F, inCone ⟨10, by omega⟩ f ∧ ¬ inCone ⟨9, by omega⟩ f :=
  ⟨witnessForm ⟨4, by omega⟩ ⟨7, by omega⟩ ⟨12, by omega⟩ ⟨8, by omega⟩,
   witness_separates ⟨4, by omega⟩ ⟨7, by omega⟩ ⟨12, by omega⟩ ⟨8, by omega⟩ .p021 ⟨1, 1, 0⟩
     (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (Or.inr ⟨rfl, rfl, rfl⟩)⟩

/-- Strict separation C_10 < C_11 via f_13 = X1^4 M_1(X) = m_5^2 + m_8^2 + m_13^2 - 3 m_9^2. -/
theorem strict_C10_C11 :
    ∃ f : Exp3 → F, inCone ⟨11, by omega⟩ f ∧ ¬ inCone ⟨10, by omega⟩ f :=
  ⟨witnessForm ⟨5, by omega⟩ ⟨8, by omega⟩ ⟨13, by omega⟩ ⟨9, by omega⟩,
   witness_separates ⟨5, by omega⟩ ⟨8, by omega⟩ ⟨13, by omega⟩ ⟨9, by omega⟩ .p021 ⟨0, 2, 0⟩
     (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (Or.inr ⟨rfl, rfl, rfl⟩)⟩

/-- Strict separation C_11 < C_12 via f_14 = X1^4 M_0(X) = m_2^2 + m_10^2 + m_14^2 - 3 m_9^2. -/
theorem strict_C11_C12 :
    ∃ f : Exp3 → F, inCone ⟨12, by omega⟩ f ∧ ¬ inCone ⟨11, by omega⟩ f :=
  ⟨witnessForm ⟨2, by omega⟩ ⟨10, by omega⟩ ⟨14, by omega⟩ ⟨9, by omega⟩,
   witness_separates ⟨2, by omega⟩ ⟨10, by omega⟩ ⟨14, by omega⟩ ⟨9, by omega⟩ .p120 ⟨0, 2, 0⟩
     (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (Or.inr ⟨rfl, rfl, rfl⟩)⟩

/-- Strict separation C_12 < C_13 via f_15 = X0^4 M_2(X) = m_1^2 + m_2^2 + m_15^2 - 3 m_7^2. -/
theorem strict_C12_C13 :
    ∃ f : Exp3 → F, inCone ⟨13, by omega⟩ f ∧ ¬ inCone ⟨12, by omega⟩ f :=
  ⟨witnessForm ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨15, by omega⟩ ⟨7, by omega⟩,
   witness_separates ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨15, by omega⟩ ⟨7, by omega⟩ .p012 ⟨2, 0, 0⟩
     (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-- Strict separation C_13 < C_14 via f_16 = X0^2 X1^2 M_2(X) = m_2^2 + m_3^2 + m_16^2 - 3 m_8^2. -/
theorem strict_C13_C14 :
    ∃ f : Exp3 → F, inCone ⟨14, by omega⟩ f ∧ ¬ inCone ⟨13, by omega⟩ f :=
  ⟨witnessForm ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨16, by omega⟩ ⟨8, by omega⟩,
   witness_separates ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨16, by omega⟩ ⟨8, by omega⟩ .p012 ⟨1, 1, 0⟩
     (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-- Strict separation C_14 < C_15 via f_17 = X1^4 M_2(X) = m_3^2 + m_4^2 + m_17^2 - 3 m_9^2. -/
theorem strict_C14_C15 :
    ∃ f : Exp3 → F, inCone ⟨15, by omega⟩ f ∧ ¬ inCone ⟨14, by omega⟩ f :=
  ⟨witnessForm ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨17, by omega⟩ ⟨9, by omega⟩,
   witness_separates ⟨3, by omega⟩ ⟨4, by omega⟩ ⟨17, by omega⟩ ⟨9, by omega⟩ .p012 ⟨0, 2, 0⟩
     (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-- Strict separation C_15 < C_16 via f_18 = X0^2 X2^2 M_2(X) = m_7^2 + m_8^2 + m_18^2 - 3 m_12^2. -/
theorem strict_C15_C16 :
    ∃ f : Exp3 → F, inCone ⟨16, by omega⟩ f ∧ ¬ inCone ⟨15, by omega⟩ f :=
  ⟨witnessForm ⟨7, by omega⟩ ⟨8, by omega⟩ ⟨18, by omega⟩ ⟨12, by omega⟩,
   witness_separates ⟨7, by omega⟩ ⟨8, by omega⟩ ⟨18, by omega⟩ ⟨12, by omega⟩ .p012 ⟨1, 0, 1⟩
     (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-- Strict separation C_16 < C_17 via f_19 = X1^2 X2^2 M_2(X) = m_8^2 + m_9^2 + m_19^2 - 3 m_13^2. -/
theorem strict_C16_C17 :
    ∃ f : Exp3 → F, inCone ⟨17, by omega⟩ f ∧ ¬ inCone ⟨16, by omega⟩ f :=
  ⟨witnessForm ⟨8, by omega⟩ ⟨9, by omega⟩ ⟨19, by omega⟩ ⟨13, by omega⟩,
   witness_separates ⟨8, by omega⟩ ⟨9, by omega⟩ ⟨19, by omega⟩ ⟨13, by omega⟩ .p012 ⟨0, 1, 1⟩
     (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-- Strict separation C_17 < C_18 via f_20 = X2^4 M_2(X) = m_12^2 + m_13^2 + m_20^2 - 3 m_16^2. -/
theorem strict_C17_C18 :
    ∃ f : Exp3 → F, inCone ⟨18, by omega⟩ f ∧ ¬ inCone ⟨17, by omega⟩ f :=
  ⟨witnessForm ⟨12, by omega⟩ ⟨13, by omega⟩ ⟨20, by omega⟩ ⟨16, by omega⟩,
   witness_separates ⟨12, by omega⟩ ⟨13, by omega⟩ ⟨20, by omega⟩ ⟨16, by omega⟩ .p012 ⟨0, 0, 2⟩
     (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (Or.inl ⟨rfl, rfl, rfl⟩)⟩

/-- Unified Main Theorem 1: All ten inclusions C_8 < C_9 < ... < C_18 in Example 3.2 are strict. -/
theorem all_ten_strict_separations :
    ∀ i : Fin 18, 8 ≤ i.val →
      ∃ f : Exp3 → F, inCone ⟨i.val + 1, by omega⟩ f ∧ ¬ inCone ⟨i.val, by omega⟩ f := by
  intro i hi
  rcases i with ⟨iv, hiv⟩
  simp only [] at hi ⊢
  match iv with
  | 8  => exact strict_C8_C9
  | 9  => exact strict_C9_C10
  | 10 => exact strict_C10_C11
  | 11 => exact strict_C11_C12
  | 12 => exact strict_C12_C13
  | 13 => exact strict_C13_C14
  | 14 => exact strict_C14_C15
  | 15 => exact strict_C15_C16
  | 16 => exact strict_C16_C17
  | 17 => exact strict_C17_C18
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _ + 18 => omega

/-- Unified Main Theorem 2 (Structural Reduction for C_8):
    Every form f in C_8 decomposes as a weighted sum of squares plus a PSD form g in S_10
    (supported on m_0..m_10, hence of degree at most 2 in X_2). -/
theorem C8_decomposition_theorem (f : Exp3 → F) (hf : inCone ⟨8, by omega⟩ f) :
    ∃ (terms : List (F × (Fin 21 → F))) (G : Sym21 F),
      (∀ t ∈ terms, fzero <f t.1) ∧
      supportedBelow 11 G ∧
      (∀ e : Exp3, 2 < e.e2 → gramMap G e = fzero) ∧
      (∀ x : F × F × F,
        evalForm 10 f x =
          listSum (terms.map fun t => t.1 *f (dot21 t.2 (monomVec x) *f dot21 t.2 (monomVec x))) +f
          evalForm 10 (gramMap G) x) ∧
      (∀ x : F × F × F, fzero ≤f evalForm 10 (gramMap G) x) := by
  rcases hf with ⟨A, hA, hApsd⟩
  have hfree : ∀ x : F × F × F, ∀ z : Fin 21 → F,
      (∀ k : Fin 21, k.val < 11 → z k = evalExp (alpha k) x) → fzero ≤f quadForm A z := by
    intro x z hz
    apply hApsd z
    apply inV_of_inH
    refine ⟨x, fun k hk => hz k ?_⟩
    change k.val ≤ 10 at hk
    omega
  obtain ⟨terms, G, hpos, hsuppG, hdecomp, hGpsd⟩ := ldl_eliminate 11 (by decide) A hfree
  refine ⟨terms, G, hpos, hsuppG, ?_, ?_, ?_⟩
  · -- Every monomial in gramMap G has e2 <= 2 (since alpha k has e2 <= 1 for k < 11)
    have halpha_e2 : ∀ k : Fin 21, k.val < 11 → (alpha k).e2 ≤ 1 := by
      intro k hk
      rcases k with ⟨kv, hkv⟩
      simp only [] at hk
      unfold alpha; simp only []
      match kv with
      | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 => decide
      | _ + 11 => omega
    intro e he2
    unfold gramMap
    calc sumFin21 (fun s => sumFin21 (fun t => if (alpha s).add (alpha t) = e then G.entry s t else fzero))
        = sumFin21 (fun _ => (fzero : F)) := by
            apply sumFin21_congr; intro s
            calc sumFin21 (fun t => if (alpha s).add (alpha t) = e then G.entry s t else fzero)
                = sumFin21 (fun _ => (fzero : F)) := by
                    apply sumFin21_congr; intro t
                    by_cases hst : s.val < 11 ∧ t.val < 11
                    · have hne : (alpha s).add (alpha t) ≠ e := by
                        intro heq
                        have hs := halpha_e2 s hst.1
                        have ht := halpha_e2 t hst.2
                        rw [← heq] at he2; unfold Exp3.add at he2; simp only [] at he2; omega
                      simp [hne]
                    · have h0 : G.entry s t = fzero := hsuppG s t (by omega)
                      simp [h0]
              _ = fzero := sumFin21_zero
      _ = fzero := sumFin21_zero
  · intro x
    rw [← hA, evalForm_gramMap A x, hdecomp (monomVec x), evalForm_gramMap G x]
  · intro x
    rw [evalForm_gramMap G x]; exact hGpsd x

end FieldOps

#print axioms all_ten_strict_separations
#print axioms C8_decomposition_theorem
#print axioms witness_separates
#print axioms ldl_eliminate
#print axioms motzkin_sos_dom_vanish

end Example32
