/-!
  OrderedRationalPairs.Core — Pure zero-axiom Nat algebra, additive order,
  and signed difference pairs (DZ).
  Zero Mathlib, zero axioms, zero Nat sub/div/mod, zero macros.
-/

namespace OrderedRationalPairs

/-! ## Section 1: Pure Nat addition and multiplication (zero axioms) -/

theorem nat_add_zero (a : Nat) : a + 0 = a := rfl

theorem nat_zero_add : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (nat_zero_add a)

theorem nat_add_succ (a b : Nat) : a + (b + 1) = (a + b) + 1 := rfl

theorem nat_succ_add (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (nat_succ_add a b)

theorem nat_add_comm (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (nat_zero_add a).symm
  | b + 1 => Eq.trans (congrArg Nat.succ (nat_add_comm a b)) (nat_succ_add b a).symm

theorem nat_add_assoc (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (nat_add_assoc a b c)

theorem nat_add_left_comm (a b c : Nat) : a + (b + c) = b + (a + c) :=
  Eq.trans (nat_add_assoc a b c).symm
    (Eq.trans (congrArg (fun t => t + c) (nat_add_comm a b)) (nat_add_assoc b a c))

theorem nat_add_right_comm (a b c : Nat) : (a + b) + c = (a + c) + b :=
  Eq.trans (nat_add_assoc a b c)
    (Eq.trans (congrArg (fun t => a + t) (nat_add_comm b c)) (nat_add_assoc a c b).symm)

theorem nat_add_add_add_comm (a b c d : Nat) : (a + b) + (c + d) = (a + c) + (b + d) := by
  rw [nat_add_assoc, nat_add_left_comm b c d, ← nat_add_assoc]

theorem nat_add4_swap_bd (a b c d : Nat) : (a + b) + (c + d) = (a + d) + (c + b) := by
  rw [nat_add_add_add_comm, nat_add_comm b d, ← nat_add_add_add_comm]

theorem nat_add4_swap_ac (a b c d : Nat) : (a + b) + (c + d) = (c + b) + (a + d) := by
  rw [nat_add_add_add_comm, nat_add_comm a c, ← nat_add_add_add_comm]

theorem nat_succ_inj {a b : Nat} (h : a + 1 = b + 1) : a = b :=
  Nat.noConfusion h (fun h' => h')

theorem nat_add_right_cancel {a b : Nat} : ∀ {c : Nat}, a + c = b + c → a = b
  | 0, h => h
  | _ + 1, h => nat_add_right_cancel (nat_succ_inj h)

theorem nat_add_left_cancel {a b c : Nat} (h : c + a = c + b) : a = b :=
  nat_add_right_cancel (Eq.trans (nat_add_comm a c) (Eq.trans h (nat_add_comm c b)))

theorem nat_succ_ne_zero (a : Nat) : a + 1 ≠ 0 :=
  fun h => Nat.noConfusion h

theorem nat_zero_ne_succ (a : Nat) : 0 ≠ a + 1 :=
  fun h => Nat.noConfusion h

theorem nat_eq_zero_of_add_eq_zero_right : ∀ {a b : Nat}, a + b = 0 → b = 0
  | _, 0, _ => rfl
  | a, b + 1, h => False.elim (nat_succ_ne_zero (a + b) h)

theorem nat_eq_zero_of_add_eq_zero_left {a b : Nat} (h : a + b = 0) : a = 0 :=
  nat_eq_zero_of_add_eq_zero_right (Eq.trans (nat_add_comm b a) h)

theorem nat_mul_zero (a : Nat) : a * 0 = 0 := rfl

theorem nat_zero_mul : ∀ a : Nat, 0 * a = 0
  | 0 => rfl
  | a + 1 => nat_zero_mul a

theorem nat_mul_succ (a b : Nat) : a * (b + 1) = a * b + a := rfl

theorem nat_succ_mul (a : Nat) : ∀ b : Nat, (a + 1) * b = a * b + b
  | 0 => rfl
  | b + 1 => by
    change (a + 1) * b + (a + 1) = (a * b + a) + (b + 1)
    rw [nat_succ_mul a b]
    rw [nat_add_assoc, nat_add_assoc]
    rw [nat_add_left_comm b a 1]

theorem nat_mul_one (a : Nat) : a * 1 = a := nat_zero_add a

theorem nat_one_mul (a : Nat) : 1 * a = a := by
  rw [nat_succ_mul 0 a, nat_zero_mul a, nat_zero_add a]

theorem nat_mul_comm (a : Nat) : ∀ b : Nat, a * b = b * a
  | 0 => (nat_zero_mul a).symm
  | b + 1 => Eq.trans (congrArg (fun t => t + a) (nat_mul_comm a b)) (nat_succ_mul b a).symm

theorem nat_mul_add (a b : Nat) : ∀ c : Nat, a * (b + c) = a * b + a * c
  | 0 => rfl
  | c + 1 => by
    change a * (b + c) + a = a * b + (a * c + a)
    rw [nat_mul_add a b c, nat_add_assoc]

theorem nat_add_mul (a b c : Nat) : (a + b) * c = a * c + b * c := by
  rw [nat_mul_comm (a + b) c, nat_mul_add c a b, nat_mul_comm c a, nat_mul_comm c b]

theorem nat_mul_assoc (a b : Nat) : ∀ c : Nat, (a * b) * c = a * (b * c)
  | 0 => rfl
  | c + 1 => by
    change (a * b) * c + a * b = a * (b * c + b)
    rw [nat_mul_assoc a b c, nat_mul_add a (b * c) b]

theorem nat_mul_left_comm (a b c : Nat) : a * (b * c) = b * (a * c) :=
  Eq.trans (nat_mul_assoc a b c).symm
    (Eq.trans (congrArg (fun t => t * c) (nat_mul_comm a b)) (nat_mul_assoc b a c))

theorem nat_mul_right_comm (a b c : Nat) : (a * b) * c = (a * c) * b :=
  Eq.trans (nat_mul_assoc a b c)
    (Eq.trans (congrArg (fun t => a * t) (nat_mul_comm b c)) (nat_mul_assoc a c b).symm)

theorem nat_mul_eq_zero : ∀ {a b : Nat}, a * b = 0 → a = 0 ∨ b = 0
  | 0, _, _ => Or.inl rfl
  | _, 0, _ => Or.inr rfl
  | a + 1, b + 1, h => by
    have h1 : (a + 1) * b + a + 1 = 0 := h
    exact False.elim (nat_succ_ne_zero _ h1)

/-! ## Section 2: Pure additive order on Nat (zero indexed Nat.le, zero Nat.sub) -/

def NatLe (a b : Nat) : Prop := ∃ k : Nat, a + k = b

def NatLt (a b : Nat) : Prop := ∃ k : Nat, a + (k + 1) = b

theorem natLe_refl (a : Nat) : NatLe a a := ⟨0, rfl⟩

theorem natLe_of_eq {a b : Nat} (h : a = b) : NatLe a b := ⟨0, h⟩

theorem natLe_of_lt {a b : Nat} (h : NatLt a b) : NatLe a b :=
  let ⟨k, hk⟩ := h
  ⟨k + 1, hk⟩

theorem natLe_trans {a b c : Nat} (h1 : NatLe a b) (h2 : NatLe b c) : NatLe a c :=
  let ⟨k1, hk1⟩ := h1
  let ⟨k2, hk2⟩ := h2
  ⟨k1 + k2, Eq.trans (nat_add_assoc a k1 k2).symm (Eq.trans (congrArg (fun t => t + k2) hk1) hk2)⟩

theorem natLt_trans {a b c : Nat} (h1 : NatLt a b) (h2 : NatLt b c) : NatLt a c :=
  let ⟨k1, hk1⟩ := h1
  let ⟨k2, hk2⟩ := h2
  ⟨k1 + 1 + k2, by
    rw [nat_add_assoc, ← nat_add_assoc a (k1 + 1) (k2 + 1), hk1, hk2]⟩

theorem natLt_of_lt_of_le {a b c : Nat} (h1 : NatLt a b) (h2 : NatLe b c) : NatLt a c :=
  let ⟨k1, hk1⟩ := h1
  let ⟨k2, hk2⟩ := h2
  ⟨k1 + k2, by
    have e : (k1 + k2) + 1 = (k1 + 1) + k2 := (nat_succ_add k1 k2).symm
    rw [e, ← nat_add_assoc, hk1, hk2]⟩

theorem natLt_of_le_of_lt {a b c : Nat} (h1 : NatLe a b) (h2 : NatLt b c) : NatLt a c :=
  let ⟨k1, hk1⟩ := h1
  let ⟨k2, hk2⟩ := h2
  ⟨k1 + k2, by
    rw [nat_add_assoc k1 k2 1, ← nat_add_assoc a k1 (k2 + 1), hk1, hk2]⟩

theorem natLt_irrefl (a : Nat) : ¬ NatLt a a := by
  intro ⟨k, hk⟩
  have h1 : a + (k + 1) = a + 0 := hk
  exact nat_succ_ne_zero k (nat_add_left_cancel h1)

theorem nat_not_le_of_lt {a b : Nat} (h : NatLt a b) : ¬ NatLe b a :=
  fun hba => natLt_irrefl a (natLt_of_lt_of_le h hba)

theorem natLe_antisymm {a b : Nat} (h1 : NatLe a b) (h2 : NatLe b a) : a = b := by
  let ⟨k1, hk1⟩ := h1
  let ⟨k2, hk2⟩ := h2
  have e : a + (k1 + k2) = a + 0 := by
    rw [← nat_add_assoc, hk1, hk2]
    rfl
  have hz : k1 + k2 = 0 := nat_add_left_cancel e
  have hk1z : k1 = 0 := nat_eq_zero_of_add_eq_zero_left hz
  rw [hk1z] at hk1
  exact hk1

theorem nat_zero_le (a : Nat) : NatLe 0 a := ⟨a, nat_zero_add a⟩

theorem nat_zero_lt_succ (a : Nat) : NatLt 0 (a + 1) := ⟨a, nat_zero_add (a + 1)⟩

theorem nat_lt_succ_self (a : Nat) : NatLt a (a + 1) := ⟨0, rfl⟩

theorem nat_pos_of_ne_zero : ∀ {a : Nat}, a ≠ 0 → NatLt 0 a
  | 0, h => False.elim (h rfl)
  | a + 1, _ => nat_zero_lt_succ a

theorem nat_ne_zero_of_pos {a : Nat} (h : NatLt 0 a) : a ≠ 0 := by
  intro ha
  rw [ha] at h
  exact natLt_irrefl 0 h

theorem nat_trichotomy : ∀ a b : Nat, NatLt a b ∨ a = b ∨ NatLt b a
  | 0, 0 => Or.inr (Or.inl rfl)
  | 0, b + 1 => Or.inl (nat_zero_lt_succ b)
  | a + 1, 0 => Or.inr (Or.inr (nat_zero_lt_succ a))
  | a + 1, b + 1 =>
    match nat_trichotomy a b with
    | Or.inl ⟨k, hk⟩ => Or.inl ⟨k, Eq.trans (nat_succ_add a (k + 1)) (congrArg Nat.succ hk)⟩
    | Or.inr (Or.inl heq) => Or.inr (Or.inl (congrArg Nat.succ heq))
    | Or.inr (Or.inr ⟨k, hk⟩) => Or.inr (Or.inr ⟨k, Eq.trans (nat_succ_add b (k + 1)) (congrArg Nat.succ hk)⟩)

theorem nat_add_le_add {a b c d : Nat} (h1 : NatLe a b) (h2 : NatLe c d) :
    NatLe (a + c) (b + d) :=
  let ⟨k1, hk1⟩ := h1
  let ⟨k2, hk2⟩ := h2
  ⟨k1 + k2, by rw [nat_add_add_add_comm, hk1, hk2]⟩

theorem nat_add_lt_add_right {a b : Nat} (c : Nat) (h : NatLt a b) :
    NatLt (a + c) (b + c) :=
  let ⟨k, hk⟩ := h
  ⟨k, by rw [nat_add_right_comm, hk]⟩

theorem nat_add_lt_add_left {a b : Nat} (c : Nat) (h : NatLt a b) :
    NatLt (c + a) (c + b) :=
  let ⟨k, hk⟩ := h
  ⟨k, by rw [nat_add_assoc, hk]⟩

theorem nat_add_lt_add {a b c d : Nat} (h1 : NatLt a b) (h2 : NatLt c d) :
    NatLt (a + c) (b + d) :=
  natLt_trans (nat_add_lt_add_right c h1) (nat_add_lt_add_left b h2)

theorem nat_le_of_add_le_add_right {a b c : Nat} (h : NatLe (a + c) (b + c)) : NatLe a b :=
  let ⟨k, hk⟩ := h
  ⟨k, nat_add_right_cancel (Eq.trans (nat_add_right_comm a k c) hk)⟩

theorem nat_lt_of_add_lt_add_right {a b c : Nat} (h : NatLt (a + c) (b + c)) : NatLt a b :=
  let ⟨k, hk⟩ := h
  ⟨k, nat_add_right_cancel (Eq.trans (nat_add_right_comm a (k + 1) c) hk)⟩

theorem nat_mul_pos {a b : Nat} (ha : NatLt 0 a) (hb : NatLt 0 b) : NatLt 0 (a * b) := by
  let ⟨ka, hka⟩ := ha
  let ⟨kb, hkb⟩ := hb
  rw [nat_zero_add] at hka
  rw [nat_zero_add] at hkb
  rw [← hka, ← hkb]
  change NatLt 0 ((ka + 1) * kb + (ka + 1))
  rw [← nat_add_assoc]
  exact nat_zero_lt_succ _

theorem nat_mul_le_mul_right {a b : Nat} (c : Nat) (h : NatLe a b) : NatLe (a * c) (b * c) :=
  let ⟨k, hk⟩ := h
  ⟨k * c, by rw [← nat_add_mul, hk]⟩

theorem nat_mul_lt_mul_right {a b c : Nat} (hc : NatLt 0 c) (h : NatLt a b) :
    NatLt (a * c) (b * c) := by
  let ⟨k, hk⟩ := h
  have hpos : NatLt 0 ((k + 1) * c) := nat_mul_pos (nat_zero_lt_succ k) hc
  let ⟨m, hm⟩ := hpos
  rw [nat_zero_add] at hm
  refine ⟨m, ?_⟩
  rw [hm, ← nat_add_mul, hk]

theorem nat_mul_lt_mul_left {a b c : Nat} (hc : NatLt 0 c) (h : NatLt a b) :
    NatLt (c * a) (c * b) := by
  rw [nat_mul_comm c a, nat_mul_comm c b]
  exact nat_mul_lt_mul_right hc h

theorem nat_mul_right_cancel {a b c : Nat} (hc : NatLt 0 c) (h : a * c = b * c) : a = b := by
  match nat_trichotomy a b with
  | Or.inl hlt =>
    have h1 := nat_mul_lt_mul_right hc hlt
    rw [h] at h1
    exact False.elim (natLt_irrefl (b * c) h1)
  | Or.inr (Or.inl heq) => exact heq
  | Or.inr (Or.inr hgt) =>
    have h1 := nat_mul_lt_mul_right hc hgt
    rw [h] at h1
    exact False.elim (natLt_irrefl (b * c) h1)

theorem nat_mul_left_cancel {a b c : Nat} (hc : NatLt 0 c) (h : c * a = c * b) : a = b :=
  nat_mul_right_cancel hc (Eq.trans (nat_mul_comm a c) (Eq.trans h (nat_mul_comm c b)))

theorem nat_lt_of_mul_lt_mul_right {a b c : Nat} (h : NatLt (a * c) (b * c)) : NatLt a b :=
  match nat_trichotomy a b with
  | Or.inl hlt => hlt
  | Or.inr (Or.inl heq) => False.elim (natLt_irrefl (a * c) (heq ▸ h))
  | Or.inr (Or.inr hgt) =>
    False.elim (nat_not_le_of_lt h (nat_mul_le_mul_right c (natLe_of_lt hgt)))

theorem nat_le_of_mul_le_mul_right {a b c : Nat} (hc : NatLt 0 c) (h : NatLe (a * c) (b * c)) :
    NatLe a b :=
  match nat_trichotomy a b with
  | Or.inl hlt => natLe_of_lt hlt
  | Or.inr (Or.inl heq) => natLe_of_eq heq
  | Or.inr (Or.inr hgt) =>
    False.elim (nat_not_le_of_lt (nat_mul_lt_mul_right hc hgt) h)

theorem nat_sq_lt_sq {a b : Nat} (h : NatLt a b) : NatLt (a * a) (b * b) := by
  have hb : NatLt 0 b := natLt_of_le_of_lt (nat_zero_le a) h
  have h1 : NatLe (a * a) (a * b) := by
    rw [nat_mul_comm a a, nat_mul_comm a b]
    exact nat_mul_le_mul_right a (natLe_of_lt h)
  have h2 : NatLt (a * b) (b * b) := nat_mul_lt_mul_right hb h
  exact natLt_of_le_of_lt h1 h2

theorem nat_lt_of_sq_lt_sq {a b : Nat} (h : NatLt (a * a) (b * b)) : NatLt a b :=
  match nat_trichotomy a b with
  | Or.inl hlt => hlt
  | Or.inr (Or.inl heq) => False.elim (natLt_irrefl (a * a) (heq ▸ h))
  | Or.inr (Or.inr hgt) => False.elim (nat_not_le_of_lt h (natLe_of_lt (nat_sq_lt_sq hgt)))

theorem nat_eq_of_sq_eq_sq {a b : Nat} (h : a * a = b * b) : a = b := by
  match nat_trichotomy a b with
  | Or.inl hlt =>
    have h1 := nat_sq_lt_sq hlt
    rw [h] at h1
    exact False.elim (natLt_irrefl (b * b) h1)
  | Or.inr (Or.inl heq) => exact heq
  | Or.inr (Or.inr hgt) =>
    have h1 := nat_sq_lt_sq hgt
    rw [h] at h1
    exact False.elim (natLt_irrefl (b * b) h1)

/-! ## Section 3: Pure Bool comparator, pow2, strong induction, and splitDiff -/

def natLtBool : Nat → Nat → Bool
  | 0, 0 => false
  | 0, _ + 1 => true
  | _ + 1, 0 => false
  | a + 1, b + 1 => natLtBool a b

theorem natLtBool_true_iff : ∀ a b : Nat, natLtBool a b = true ↔ NatLt a b
  | 0, 0 => ⟨fun h => Bool.noConfusion h, fun h => False.elim (natLt_irrefl 0 h)⟩
  | 0, b + 1 => ⟨fun _ => nat_zero_lt_succ b, fun _ => rfl⟩
  | a + 1, 0 => ⟨fun h => Bool.noConfusion h, fun ⟨k, hk⟩ => False.elim (nat_succ_ne_zero _ (Eq.trans (nat_succ_add a (k + 1)).symm hk))⟩
  | a + 1, b + 1 =>
    let ih := natLtBool_true_iff a b
    ⟨fun h =>
      let ⟨k, hk⟩ := ih.mp h
      ⟨k, Eq.trans (nat_succ_add a (k + 1)) (congrArg Nat.succ hk)⟩,
     fun ⟨k, hk⟩ =>
      ih.mpr ⟨k, nat_succ_inj (Eq.trans (nat_succ_add a (k + 1)).symm hk)⟩⟩

theorem natLtBool_false_iff (a b : Nat) : natLtBool a b = false ↔ NatLe b a := by
  constructor
  · intro h
    match nat_trichotomy a b with
    | Or.inl hlt =>
      have ht : natLtBool a b = true := (natLtBool_true_iff a b).mpr hlt
      rw [h] at ht
      exact Bool.noConfusion ht
    | Or.inr (Or.inl heq) => exact natLe_of_eq heq.symm
    | Or.inr (Or.inr hgt) => exact natLe_of_lt hgt
  · intro hle
    match h : natLtBool a b with
    | false => rfl
    | true =>
      have hlt : NatLt a b := (natLtBool_true_iff a b).mp h
      exact False.elim (nat_not_le_of_lt hlt hle)

def pow2 : Nat → Nat
  | 0 => 1
  | n + 1 => pow2 n + pow2 n

theorem pow2_pos : ∀ n : Nat, NatLt 0 (pow2 n)
  | 0 => nat_zero_lt_succ 0
  | n + 1 => natLt_trans (pow2_pos n) (nat_add_lt_add_left (pow2 n) (pow2_pos n))

theorem nat_lt_pow2 : ∀ n : Nat, NatLt n (pow2 n)
  | 0 => nat_zero_lt_succ 0
  | n + 1 => by
    have ih : NatLt n (pow2 n) := nat_lt_pow2 n
    have hp : NatLt 0 (pow2 n) := pow2_pos n
    let ⟨k1, hk1⟩ := ih
    let ⟨k2, hk2⟩ := hp
    rw [nat_zero_add] at hk2
    refine ⟨k1 + k2, ?_⟩
    have hsum : (n + (k1 + 1)) + (k2 + 1) = pow2 n + pow2 n :=
      Eq.trans (congrArg (fun t => t + (k2 + 1)) hk1) (congrArg (fun t => pow2 n + t) hk2)
    change (n + 1) + ((k1 + k2) + 1) = pow2 n + pow2 n
    rw [← hsum]
    rw [nat_succ_add, nat_add_assoc, nat_add_assoc, nat_add_assoc]
    rw [nat_add_assoc n (k1 + 1) (k2 + 1), nat_add_assoc k1 1 (k2 + 1)]
    rw [nat_add_left_comm 1 k2 1]

theorem nat_strong_ind_aux (P : Nat → Prop)
    (step : ∀ n, (∀ m, NatLt m n → P m) → P n) :
    ∀ bound n : Nat, NatLe n bound → P n
  | 0, n, hle => by
    have hn0 : n = 0 := natLe_antisymm hle (nat_zero_le n)
    rw [hn0]
    exact step 0 (fun m hm => False.elim (nat_not_le_of_lt hm (nat_zero_le m)))
  | bound + 1, n, hle =>
    step n (fun m hm =>
      have hlt : NatLt m (bound + 1) := natLt_of_lt_of_le hm hle
      let ⟨k, hk⟩ := hlt
      have hmb : NatLe m bound := ⟨k, nat_succ_inj hk⟩
      nat_strong_ind_aux P step bound m hmb)

theorem nat_strong_ind (P : Nat → Prop)
    (step : ∀ n, (∀ m, NatLt m n → P m) → P n) : ∀ n : Nat, P n :=
  fun n => nat_strong_ind_aux P step n n (natLe_refl n)

def splitDiff : Nat → Nat → Bool × Nat
  | 0, 0 => (true, 0)
  | p + 1, 0 => (true, p)
  | 0, m + 1 => (false, m)
  | p + 1, m + 1 => splitDiff p m

theorem splitDiff_pos_spec : ∀ p m k : Nat, p ≠ m → splitDiff p m = (true, k) → m + (k + 1) = p
  | 0, 0, _, hne, _ => False.elim (hne rfl)
  | p + 1, 0, k, _, h => by
    have hk : p = k := congrArg Prod.snd h
    rw [nat_zero_add, hk]
  | 0, _ + 1, _, _, h => by
    have hf : false = true := congrArg Prod.fst h
    exact Bool.noConfusion hf
  | p + 1, m + 1, k, hne, h => by
    have hne' : p ≠ m := fun heq => hne (congrArg Nat.succ heq)
    have ih := splitDiff_pos_spec p m k hne' h
    exact Eq.trans (nat_succ_add m (k + 1)) (congrArg Nat.succ ih)

theorem splitDiff_neg_spec : ∀ p m k : Nat, splitDiff p m = (false, k) → p + (k + 1) = m
  | 0, 0, _, h => by
    have hf : true = false := congrArg Prod.fst h
    exact Bool.noConfusion hf
  | _ + 1, 0, _, h => by
    have hf : true = false := congrArg Prod.fst h
    exact Bool.noConfusion hf
  | 0, m + 1, k, h => by
    have hk : m = k := congrArg Prod.snd h
    rw [nat_zero_add, hk]
  | p + 1, m + 1, k, h => by
    have ih := splitDiff_neg_spec p m k h
    exact Eq.trans (nat_succ_add p (k + 1)) (congrArg Nat.succ ih)

/-! ## Section 4: Signed difference pairs DZ (zero Quot, zero Nat.sub) -/

set_option genInjectivity false in
structure DZ where
  p : Nat
  m : Nat

namespace DZ

def zero : DZ := ⟨0, 0⟩
def one : DZ := ⟨1, 0⟩
def ofNat (n : Nat) : DZ := ⟨n, 0⟩
def add (x y : DZ) : DZ := ⟨x.p + y.p, x.m + y.m⟩
def neg (x : DZ) : DZ := ⟨x.m, x.p⟩
def sub (x y : DZ) : DZ := add x (neg y)
def mul (x y : DZ) : DZ := ⟨x.p * y.p + x.m * y.m, x.p * y.m + x.m * y.p⟩

def eq (x y : DZ) : Prop := x.p + y.m = y.p + x.m
def lt (x y : DZ) : Prop := NatLt (x.p + y.m) (y.p + x.m)
def le (x y : DZ) : Prop := NatLe (x.p + y.m) (y.p + x.m)
def pos (x : DZ) : Prop := NatLt x.m x.p
def nonneg (x : DZ) : Prop := NatLe x.m x.p
def ltBool (x y : DZ) : Bool := natLtBool (x.p + y.m) (y.p + x.m)

theorem eq_refl (x : DZ) : eq x x := rfl

theorem eq_symm {x y : DZ} (h : eq x y) : eq y x := h.symm

theorem eq_trans {x y z : DZ} (h1 : eq x y) (h2 : eq y z) : eq x z := by
  have s : (x.p + y.m) + (y.p + z.m) = (y.p + x.m) + (z.p + y.m) :=
    Eq.trans (congrArg (fun t => t + (y.p + z.m)) h1) (congrArg (fun t => (y.p + x.m) + t) h2)
  have l : (x.p + y.m) + (y.p + z.m) = (x.p + z.m) + (y.p + y.m) :=
    nat_add4_swap_bd x.p y.m y.p z.m
  have r : (y.p + x.m) + (z.p + y.m) = (z.p + x.m) + (y.p + y.m) :=
    nat_add4_swap_ac y.p x.m z.p y.m
  exact nat_add_right_cancel (Eq.trans l.symm (Eq.trans s r))

theorem add_congr {x1 x2 y1 y2 : DZ} (hx : eq x1 x2) (hy : eq y1 y2) :
    eq (add x1 y1) (add x2 y2) := by
  show (x1.p + y1.p) + (x2.m + y2.m) = (x2.p + y2.p) + (x1.m + y1.m)
  rw [nat_add_add_add_comm x1.p y1.p x2.m y2.m, hx, hy, ← nat_add_add_add_comm]

theorem neg_congr {x y : DZ} (h : eq x y) : eq (neg x) (neg y) := by
  show x.m + y.p = y.m + x.p
  rw [nat_add_comm x.m y.p, nat_add_comm y.m x.p]
  exact h.symm

theorem sub_congr {x1 x2 y1 y2 : DZ} (hx : eq x1 x2) (hy : eq y1 y2) :
    eq (sub x1 y1) (sub x2 y2) :=
  add_congr hx (neg_congr hy)

theorem mul_congr_left {x1 x2 : DZ} (y : DZ) (hx : eq x1 x2) :
    eq (mul x1 y) (mul x2 y) := by
  show (x1.p * y.p + x1.m * y.m) + (x2.p * y.m + x2.m * y.p) =
       (x2.p * y.p + x2.m * y.m) + (x1.p * y.m + x1.m * y.p)
  have e1 : (x1.p * y.p + x1.m * y.m) + (x2.p * y.m + x2.m * y.p) =
            (x1.p + x2.m) * y.p + (x2.p + x1.m) * y.m := by
    rw [nat_add_mul, nat_add_mul]
    exact nat_add4_swap_bd (x1.p * y.p) (x1.m * y.m) (x2.p * y.m) (x2.m * y.p)
  have e2 : (x2.p * y.p + x2.m * y.m) + (x1.p * y.m + x1.m * y.p) =
            (x2.p + x1.m) * y.p + (x1.p + x2.m) * y.m := by
    rw [nat_add_mul, nat_add_mul]
    exact nat_add4_swap_bd (x2.p * y.p) (x2.m * y.m) (x1.p * y.m) (x1.m * y.p)
  rw [e1, e2, hx]

theorem mul_comm (x y : DZ) : eq (mul x y) (mul y x) := by
  show (x.p * y.p + x.m * y.m) + (y.p * x.m + y.m * x.p) =
       (y.p * x.p + y.m * x.m) + (x.p * y.m + x.m * y.p)
  rw [nat_mul_comm x.p y.p, nat_mul_comm x.m y.m, nat_mul_comm y.p x.m, nat_mul_comm y.m x.p]
  rw [nat_add_comm (x.m * y.p) (x.p * y.m)]

theorem mul_congr_right (x : DZ) {y1 y2 : DZ} (hy : eq y1 y2) :
    eq (mul x y1) (mul x y2) :=
  eq_trans (mul_comm x y1) (eq_trans (mul_congr_left x hy) (mul_comm y2 x))

theorem mul_congr {x1 x2 y1 y2 : DZ} (hx : eq x1 x2) (hy : eq y1 y2) :
    eq (mul x1 y1) (mul x2 y2) :=
  eq_trans (mul_congr_left y1 hx) (mul_congr_right x2 hy)

theorem add_comm (x y : DZ) : eq (add x y) (add y x) := by
  show (x.p + y.p) + (y.m + x.m) = (y.p + x.p) + (x.m + y.m)
  rw [nat_add_comm x.p y.p, nat_add_comm y.m x.m]

theorem add_assoc (x y z : DZ) : eq (add (add x y) z) (add x (add y z)) := by
  show ((x.p + y.p) + z.p) + (x.m + (y.m + z.m)) = (x.p + (y.p + z.p)) + ((x.m + y.m) + z.m)
  rw [nat_add_assoc x.p y.p z.p, nat_add_assoc x.m y.m z.m]

theorem add_zero (x : DZ) : eq (add x zero) x := by
  show (x.p + 0) + x.m = x.p + (x.m + 0)
  rfl

theorem zero_add (x : DZ) : eq (add zero x) x :=
  eq_trans (add_comm zero x) (add_zero x)

theorem add_neg_self (x : DZ) : eq (add x (neg x)) zero := by
  show (x.p + x.m) + 0 = 0 + (x.m + x.p)
  rw [nat_add_zero, nat_zero_add, nat_add_comm]

theorem neg_add_self (x : DZ) : eq (add (neg x) x) zero :=
  eq_trans (add_comm (neg x) x) (add_neg_self x)

theorem sub_self (x : DZ) : eq (sub x x) zero := add_neg_self x

theorem neg_neg (x : DZ) : neg (neg x) = x := rfl

theorem neg_zero : eq (neg zero) zero := rfl

theorem neg_add (x y : DZ) : neg (add x y) = add (neg x) (neg y) := rfl

theorem mul_zero (x : DZ) : eq (mul x zero) zero := by
  show (x.p * 0 + x.m * 0) + 0 = 0 + (x.p * 0 + x.m * 0)
  rfl

theorem zero_mul (x : DZ) : eq (mul zero x) zero :=
  eq_trans (mul_comm zero x) (mul_zero x)

theorem mul_one (x : DZ) : eq (mul x one) x := by
  show (x.p * 1 + x.m * 0) + x.m = x.p + (x.p * 0 + x.m * 1)
  rw [nat_mul_one, nat_mul_one, nat_mul_zero, nat_mul_zero, nat_zero_add, nat_add_zero]

theorem one_mul (x : DZ) : eq (mul one x) x :=
  eq_trans (mul_comm one x) (mul_one x)

theorem mul_neg (x y : DZ) : eq (mul x (neg y)) (neg (mul x y)) := by
  show (x.p * y.m + x.m * y.p) + (x.p * y.p + x.m * y.m) =
       (x.p * y.m + x.m * y.p) + (x.p * y.p + x.m * y.m)
  rfl

theorem neg_mul (x y : DZ) : eq (mul (neg x) y) (neg (mul x y)) :=
  eq_trans (mul_comm (neg x) y) (eq_trans (mul_neg y x) (neg_congr (mul_comm y x)))

theorem mul_add (x y z : DZ) : eq (mul x (add y z)) (add (mul x y) (mul x z)) := by
  show (x.p * (y.p + z.p) + x.m * (y.m + z.m)) +
       ((x.p * y.m + x.m * y.p) + (x.p * z.m + x.m * z.p)) =
       ((x.p * y.p + x.m * y.m) + (x.p * z.p + x.m * z.m)) +
       (x.p * (y.m + z.m) + x.m * (y.p + z.p))
  rw [nat_mul_add, nat_mul_add, nat_mul_add, nat_mul_add]
  rw [nat_add_add_add_comm (x.p * y.p) (x.p * z.p) (x.m * y.m) (x.m * z.m)]
  rw [nat_add_add_add_comm (x.p * y.m) (x.p * z.m) (x.m * y.p) (x.m * z.p)]

theorem add_mul (x y z : DZ) : eq (mul (add x y) z) (add (mul x z) (mul y z)) :=
  eq_trans (mul_comm (add x y) z)
    (eq_trans (mul_add z x y) (add_congr (mul_comm z x) (mul_comm z y)))

theorem mul_sub (x y z : DZ) : eq (mul x (sub y z)) (sub (mul x y) (mul x z)) :=
  eq_trans (mul_add x y (neg z)) (add_congr (eq_refl _) (mul_neg x z))

theorem sub_mul (x y z : DZ) : eq (mul (sub x y) z) (sub (mul x z) (mul y z)) :=
  eq_trans (add_mul x (neg y) z) (add_congr (eq_refl _) (neg_mul y z))

theorem mul_assoc (x y z : DZ) : eq (mul (mul x y) z) (mul x (mul y z)) := by
  have hp : (x.p * y.p + x.m * y.m) * z.p + (x.p * y.m + x.m * y.p) * z.m =
            x.p * (y.p * z.p + y.m * z.m) + x.m * (y.p * z.m + y.m * z.p) := by
    rw [nat_add_mul, nat_add_mul, nat_mul_add, nat_mul_add]
    rw [nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
    rw [nat_add_add_add_comm]
    rw [nat_add_comm (x.m * (y.m * z.p)) (x.m * (y.p * z.m))]
  have hm : (x.p * y.p + x.m * y.m) * z.m + (x.p * y.m + x.m * y.p) * z.p =
            x.p * (y.p * z.m + y.m * z.p) + x.m * (y.p * z.p + y.m * z.m) := by
    rw [nat_add_mul, nat_add_mul, nat_mul_add, nat_mul_add]
    rw [nat_mul_assoc, nat_mul_assoc, nat_mul_assoc, nat_mul_assoc]
    rw [nat_add_add_add_comm]
    rw [nat_add_comm (x.m * (y.m * z.m)) (x.m * (y.p * z.p))]
  show ((x.p * y.p + x.m * y.m) * z.p + (x.p * y.m + x.m * y.p) * z.m) +
       (x.p * (y.p * z.m + y.m * z.p) + x.m * (y.p * z.p + y.m * z.m)) =
       (x.p * (y.p * z.p + y.m * z.m) + x.m * (y.p * z.m + y.m * z.p)) +
       ((x.p * y.p + x.m * y.m) * z.m + (x.p * y.m + x.m * y.p) * z.p)
  rw [hp, hm]

theorem ofNat_add (a b : Nat) : ofNat (a + b) = add (ofNat a) (ofNat b) := rfl

theorem ofNat_mul (a b : Nat) : eq (ofNat (a * b)) (mul (ofNat a) (ofNat b)) := by
  show (a * b) + (a * 0 + 0 * b) = (a * b + 0 * 0) + 0
  rw [nat_mul_zero, nat_zero_mul]

theorem ofNat_eq_iff (a b : Nat) : eq (ofNat a) (ofNat b) ↔ a = b :=
  ⟨fun h => h, fun h => h⟩

theorem ofNat_lt_iff (a b : Nat) : lt (ofNat a) (ofNat b) ↔ NatLt a b :=
  ⟨fun h => h, fun h => h⟩

theorem ofNat_pos_iff (a : Nat) : pos (ofNat a) ↔ NatLt 0 a :=
  ⟨fun h => h, fun h => h⟩

theorem ofNat_nonneg (a : Nat) : nonneg (ofNat a) := nat_zero_le a

theorem eq_zero_iff (x : DZ) : eq x zero ↔ x.p = x.m := by
  constructor
  · intro h
    have h' : x.p = 0 + x.m := h
    rw [nat_zero_add] at h'
    exact h'
  · intro h
    show x.p + 0 = 0 + x.m
    rw [nat_zero_add]
    exact h

theorem lt_congr {x1 x2 y1 y2 : DZ} (hx : eq x1 x2) (hy : eq y1 y2) (h : lt x1 y1) :
    lt x2 y2 := by
  have h1 : NatLt ((x1.p + y1.m) + (x2.p + y2.m)) ((y1.p + x1.m) + (x2.p + y2.m)) :=
    nat_add_lt_add_right (x2.p + y2.m) h
  have eL : (x1.p + y1.m) + (x2.p + y2.m) = (x2.p + y2.m) + (x1.p + y1.m) := nat_add_comm _ _
  have eR : (y1.p + x1.m) + (x2.p + y2.m) = (y2.p + x2.m) + (x1.p + y1.m) := by
    have t1 : (y1.p + x1.m) + (x2.p + y2.m) = (x2.p + x1.m) + (y1.p + y2.m) :=
      nat_add4_swap_ac y1.p x1.m x2.p y2.m
    have t2 : (x1.p + x2.m) + (y2.p + y1.m) = (y2.p + x2.m) + (x1.p + y1.m) :=
      nat_add4_swap_ac x1.p x2.m y2.p y1.m
    rw [t1, ← hx, hy, t2]
  rw [eL, eR] at h1
  exact nat_lt_of_add_lt_add_right h1

theorem le_congr {x1 x2 y1 y2 : DZ} (hx : eq x1 x2) (hy : eq y1 y2) (h : le x1 y1) :
    le x2 y2 := by
  have h1 : NatLe ((x1.p + y1.m) + (x2.p + y2.m)) ((y1.p + x1.m) + (x2.p + y2.m)) :=
    nat_add_le_add h (natLe_refl _)
  have eL : (x1.p + y1.m) + (x2.p + y2.m) = (x2.p + y2.m) + (x1.p + y1.m) := nat_add_comm _ _
  have eR : (y1.p + x1.m) + (x2.p + y2.m) = (y2.p + x2.m) + (x1.p + y1.m) := by
    have t1 : (y1.p + x1.m) + (x2.p + y2.m) = (x2.p + x1.m) + (y1.p + y2.m) :=
      nat_add4_swap_ac y1.p x1.m x2.p y2.m
    have t2 : (x1.p + x2.m) + (y2.p + y1.m) = (y2.p + x2.m) + (x1.p + y1.m) :=
      nat_add4_swap_ac x1.p x2.m y2.p y1.m
    rw [t1, ← hx, hy, t2]
  rw [eL, eR] at h1
  exact nat_le_of_add_le_add_right h1

theorem pos_iff_zero_lt (x : DZ) : pos x ↔ lt zero x := by
  constructor
  · intro h
    show NatLt (0 + x.m) (x.p + 0)
    rw [nat_zero_add]
    exact h
  · intro h
    have h' : NatLt (0 + x.m) x.p := h
    rw [nat_zero_add] at h'
    exact h'

theorem nonneg_iff_zero_le (x : DZ) : nonneg x ↔ le zero x := by
  constructor
  · intro h
    show NatLe (0 + x.m) (x.p + 0)
    rw [nat_zero_add]
    exact h
  · intro h
    have h' : NatLe (0 + x.m) x.p := h
    rw [nat_zero_add] at h'
    exact h'

theorem pos_congr {x y : DZ} (h : eq x y) (hx : pos x) : pos y :=
  (pos_iff_zero_lt y).mpr (lt_congr (eq_refl zero) h ((pos_iff_zero_lt x).mp hx))

theorem nonneg_congr {x y : DZ} (h : eq x y) (hx : nonneg x) : nonneg y :=
  (nonneg_iff_zero_le y).mpr (le_congr (eq_refl zero) h ((nonneg_iff_zero_le x).mp hx))

theorem lt_irrefl (x : DZ) : ¬ lt x x := natLt_irrefl (x.p + x.m)

theorem le_refl (x : DZ) : le x x := natLe_refl (x.p + x.m)

theorem le_of_lt {x y : DZ} (h : lt x y) : le x y := natLe_of_lt h

theorem le_of_eq {x y : DZ} (h : eq x y) : le x y := natLe_of_eq h

theorem not_le_of_lt {x y : DZ} (h : lt x y) : ¬ le y x := nat_not_le_of_lt h

theorem trichotomy (x y : DZ) : lt x y ∨ eq x y ∨ lt y x :=
  nat_trichotomy (x.p + y.m) (y.p + x.m)

theorem lt_trans {x y z : DZ} (h1 : lt x y) (h2 : lt y z) : lt x z := by
  have s : NatLt ((x.p + y.m) + (y.p + z.m)) ((y.p + x.m) + (z.p + y.m)) :=
    nat_add_lt_add h1 h2
  have l : (x.p + y.m) + (y.p + z.m) = (x.p + z.m) + (y.p + y.m) :=
    nat_add4_swap_bd x.p y.m y.p z.m
  have r : (y.p + x.m) + (z.p + y.m) = (z.p + x.m) + (y.p + y.m) :=
    nat_add4_swap_ac y.p x.m z.p y.m
  rw [l, r] at s
  exact nat_lt_of_add_lt_add_right s

theorem le_trans {x y z : DZ} (h1 : le x y) (h2 : le y z) : le x z := by
  have s : NatLe ((x.p + y.m) + (y.p + z.m)) ((y.p + x.m) + (z.p + y.m)) :=
    nat_add_le_add h1 h2
  have l : (x.p + y.m) + (y.p + z.m) = (x.p + z.m) + (y.p + y.m) :=
    nat_add4_swap_bd x.p y.m y.p z.m
  have r : (y.p + x.m) + (z.p + y.m) = (z.p + x.m) + (y.p + y.m) :=
    nat_add4_swap_ac y.p x.m z.p y.m
  rw [l, r] at s
  exact nat_le_of_add_le_add_right s

theorem lt_of_lt_of_le {x y z : DZ} (h1 : lt x y) (h2 : le y z) : lt x z :=
  match trichotomy y z with
  | Or.inl hlt => lt_trans h1 hlt
  | Or.inr (Or.inl heq) => lt_congr (eq_refl x) heq h1
  | Or.inr (Or.inr hgt) => False.elim (not_le_of_lt hgt h2)

theorem lt_of_le_of_lt {x y z : DZ} (h1 : le x y) (h2 : lt y z) : lt x z :=
  match trichotomy x y with
  | Or.inl hlt => lt_trans hlt h2
  | Or.inr (Or.inl heq) => lt_congr (eq_symm heq) (eq_refl z) h2
  | Or.inr (Or.inr hgt) => False.elim (not_le_of_lt hgt h1)

theorem lt_iff_pos_sub (x y : DZ) : lt x y ↔ pos (sub y x) := by
  show NatLt (x.p + y.m) (y.p + x.m) ↔ NatLt (y.m + x.p) (y.p + x.m)
  rw [nat_add_comm y.m x.p]

theorem neg_lt_neg_iff (x y : DZ) : lt (neg y) (neg x) ↔ lt x y := by
  show NatLt (y.m + x.p) (x.m + y.p) ↔ NatLt (x.p + y.m) (y.p + x.m)
  rw [nat_add_comm y.m x.p, nat_add_comm x.m y.p]

theorem add_lt_add_right {x y : DZ} (z : DZ) (h : lt x y) : lt (add x z) (add y z) := by
  show NatLt ((x.p + z.p) + (y.m + z.m)) ((y.p + z.p) + (x.m + z.m))
  rw [nat_add_add_add_comm x.p z.p y.m z.m, nat_add_add_add_comm y.p z.p x.m z.m]
  exact nat_add_lt_add_right (z.p + z.m) h

theorem add_lt_add_left {x y : DZ} (z : DZ) (h : lt x y) : lt (add z x) (add z y) :=
  lt_congr (add_comm x z) (add_comm y z) (add_lt_add_right z h)

theorem add_le_add_right {x y : DZ} (z : DZ) (h : le x y) : le (add x z) (add y z) := by
  show NatLe ((x.p + z.p) + (y.m + z.m)) ((y.p + z.p) + (x.m + z.m))
  rw [nat_add_add_add_comm x.p z.p y.m z.m, nat_add_add_add_comm y.p z.p x.m z.m]
  exact nat_add_le_add h (natLe_refl (z.p + z.m))

theorem pos_add {x y : DZ} (hx : pos x) (hy : pos y) : pos (add x y) :=
  nat_add_lt_add hx hy

theorem mul_pos {x y : DZ} (hx : pos x) (hy : pos y) : pos (mul x y) := by
  let ⟨kx, hkx⟩ := hx
  let ⟨ky, hky⟩ := hy
  show NatLt (x.p * y.m + x.m * y.p) (x.p * y.p + x.m * y.m)
  rw [← hkx, ← hky]
  have eL : (x.m + (kx + 1)) * y.m + x.m * (y.m + (ky + 1)) =
            (x.m * y.m + x.m * y.m) + ((kx + 1) * y.m + x.m * (ky + 1)) := by
    rw [nat_add_mul, nat_mul_add, nat_add_add_add_comm]
  have eR : (x.m + (kx + 1)) * (y.m + (ky + 1)) + x.m * y.m =
            ((x.m * y.m + x.m * y.m) + ((kx + 1) * y.m + x.m * (ky + 1))) + (kx + 1) * (ky + 1) := by
    rw [nat_add_mul x.m (kx + 1) (y.m + (ky + 1))]
    rw [nat_mul_add x.m y.m (ky + 1), nat_mul_add (kx + 1) y.m (ky + 1)]
    rw [nat_add_right_comm (x.m * y.m + x.m * (ky + 1)) ((kx + 1) * y.m + (kx + 1) * (ky + 1)) (x.m * y.m)]
    rw [← nat_add_assoc (x.m * y.m + x.m * (ky + 1) + x.m * y.m) ((kx + 1) * y.m) ((kx + 1) * (ky + 1))]
    rw [nat_add_right_comm (x.m * y.m) (x.m * (ky + 1)) (x.m * y.m)]
    rw [nat_add_assoc (x.m * y.m + x.m * y.m) (x.m * (ky + 1)) ((kx + 1) * y.m)]
    rw [nat_add_comm (x.m * (ky + 1)) ((kx + 1) * y.m)]
  rw [eL, eR]
  have hpp : NatLt 0 ((kx + 1) * (ky + 1)) := nat_mul_pos (nat_zero_lt_succ kx) (nat_zero_lt_succ ky)
  let ⟨m, hm⟩ := hpp
  rw [nat_zero_add] at hm
  exact ⟨m, by rw [hm]⟩

theorem mul_lt_mul_of_pos_right {x y z : DZ} (hz : pos z) (h : lt x y) :
    lt (mul x z) (mul y z) := by
  have hsub : pos (sub y x) := (lt_iff_pos_sub x y).mp h
  have hmp : pos (mul (sub y x) z) := mul_pos hsub hz
  have hcon : pos (sub (mul y z) (mul x z)) := pos_congr (sub_mul y x z) hmp
  exact (lt_iff_pos_sub (mul x z) (mul y z)).mpr hcon

theorem mul_lt_mul_of_pos_left {x y z : DZ} (hz : pos z) (h : lt x y) :
    lt (mul z x) (mul z y) :=
  lt_congr (mul_comm x z) (mul_comm y z) (mul_lt_mul_of_pos_right hz h)

theorem mul_lt_mul_of_pos_right_iff {x y z : DZ} (hz : pos z) :
    lt (mul x z) (mul y z) ↔ lt x y := by
  constructor
  · intro h
    match trichotomy x y with
    | Or.inl hlt => exact hlt
    | Or.inr (Or.inl heq) =>
      exact False.elim (lt_irrefl (mul y z) (lt_congr (mul_congr_left z heq) (eq_refl _) h))
    | Or.inr (Or.inr hgt) =>
      exact False.elim (lt_irrefl (mul x z) (lt_trans h (mul_lt_mul_of_pos_right hz hgt)))
  · exact mul_lt_mul_of_pos_right hz

theorem mul_le_mul_of_pos_right {x y z : DZ} (hz : pos z) (h : le x y) :
    le (mul x z) (mul y z) :=
  match trichotomy x y with
  | Or.inl hlt => le_of_lt (mul_lt_mul_of_pos_right hz hlt)
  | Or.inr (Or.inl heq) => le_of_eq (mul_congr_left z heq)
  | Or.inr (Or.inr hgt) => False.elim (not_le_of_lt hgt h)

theorem mul_le_mul_of_pos_right_iff {x y z : DZ} (hz : pos z) :
    le (mul x z) (mul y z) ↔ le x y := by
  constructor
  · intro h
    match trichotomy x y with
    | Or.inl hlt => exact le_of_lt hlt
    | Or.inr (Or.inl heq) => exact le_of_eq heq
    | Or.inr (Or.inr hgt) =>
      exact False.elim (not_le_of_lt (mul_lt_mul_of_pos_right hz hgt) h)
  · exact mul_le_mul_of_pos_right hz

theorem mul_right_cancel {x y z : DZ} (hz : ¬ eq z zero) (h : eq (mul x z) (mul y z)) :
    eq x y := by
  match trichotomy z zero with
  | Or.inl hlt =>
    have hneg : pos (neg z) := (pos_iff_zero_lt (neg z)).mpr ((neg_lt_neg_iff zero (neg z)).mp hlt)
    have heq' : eq (mul x (neg z)) (mul y (neg z)) :=
      eq_trans (mul_neg x z) (eq_trans (neg_congr h) (eq_symm (mul_neg y z)))
    match trichotomy x y with
    | Or.inl hxy =>
      exact False.elim (lt_irrefl (mul y (neg z)) (lt_congr heq' (eq_refl _) (mul_lt_mul_of_pos_right hneg hxy)))
    | Or.inr (Or.inl hxy) => exact hxy
    | Or.inr (Or.inr hyx) =>
      exact False.elim (lt_irrefl (mul x (neg z)) (lt_congr (eq_symm heq') (eq_refl _) (mul_lt_mul_of_pos_right hneg hyx)))
  | Or.inr (Or.inl heqz) => exact False.elim (hz heqz)
  | Or.inr (Or.inr hgt) =>
    have hpos : pos z := (pos_iff_zero_lt z).mpr hgt
    match trichotomy x y with
    | Or.inl hxy =>
      exact False.elim (lt_irrefl (mul y z) (lt_congr h (eq_refl _) (mul_lt_mul_of_pos_right hpos hxy)))
    | Or.inr (Or.inl hxy) => exact hxy
    | Or.inr (Or.inr hyx) =>
      exact False.elim (lt_irrefl (mul x z) (lt_congr (eq_symm h) (eq_refl _) (mul_lt_mul_of_pos_right hpos hyx)))

theorem mul_left_cancel {x y z : DZ} (hz : ¬ eq z zero) (h : eq (mul z x) (mul z y)) :
    eq x y :=
  mul_right_cancel hz (eq_trans (mul_comm x z) (eq_trans h (mul_comm z y)))

theorem mul_eq_zero_iff {x y : DZ} : eq (mul x y) zero ↔ eq x zero ∨ eq y zero := by
  constructor
  · intro h
    match trichotomy y zero with
    | Or.inr (Or.inl hy) => exact Or.inr hy
    | Or.inl hy =>
      have hne : ¬ eq y zero := fun he => lt_irrefl zero (lt_congr he (eq_refl zero) hy)
      exact Or.inl (mul_right_cancel hne (eq_trans h (eq_symm (zero_mul y))))
    | Or.inr (Or.inr hy) =>
      have hne : ¬ eq y zero := fun he => lt_irrefl zero (lt_congr (eq_refl zero) he hy)
      exact Or.inl (mul_right_cancel hne (eq_trans h (eq_symm (zero_mul y))))
  · intro h
    match h with
    | Or.inl hx => exact eq_trans (mul_congr_left y hx) (zero_mul y)
    | Or.inr hy => exact eq_trans (mul_congr_right x hy) (mul_zero x)

theorem sq_pos_of_ne_zero {x : DZ} (hx : ¬ eq x zero) : pos (mul x x) := by
  match trichotomy x zero with
  | Or.inl hlt =>
    have hneg : pos (neg x) := (pos_iff_zero_lt (neg x)).mpr ((neg_lt_neg_iff zero (neg x)).mp hlt)
    have hprod : pos (mul (neg x) (neg x)) := mul_pos hneg hneg
    have heq : eq (mul (neg x) (neg x)) (mul x x) :=
      eq_trans (neg_mul x (neg x)) (eq_trans (neg_congr (mul_neg x x)) (eq_refl _))
    exact pos_congr heq hprod
  | Or.inr (Or.inl heq) => exact False.elim (hx heq)
  | Or.inr (Or.inr hgt) =>
    have hpos : pos x := (pos_iff_zero_lt x).mpr hgt
    exact mul_pos hpos hpos

theorem sq_nonneg (x : DZ) : nonneg (mul x x) := by
  match trichotomy x zero with
  | Or.inr (Or.inl heq) =>
    have h0 : eq (mul x x) zero := mul_eq_zero_iff.mpr (Or.inl heq)
    exact nonneg_congr (eq_symm h0) (natLe_refl 0)
  | Or.inl hlt =>
    have hne : ¬ eq x zero := fun he => lt_irrefl zero (lt_congr he (eq_refl zero) hlt)
    exact natLe_of_lt (sq_pos_of_ne_zero hne)
  | Or.inr (Or.inr hgt) =>
    have hne : ¬ eq x zero := fun he => lt_irrefl zero (lt_congr (eq_refl zero) he hgt)
    exact natLe_of_lt (sq_pos_of_ne_zero hne)

theorem ltBool_true_iff (x y : DZ) : ltBool x y = true ↔ lt x y :=
  natLtBool_true_iff (x.p + y.m) (y.p + x.m)

theorem ltBool_false_iff (x y : DZ) : ltBool x y = false ↔ le y x :=
  natLtBool_false_iff (x.p + y.m) (y.p + x.m)

end DZ
end OrderedRationalPairs
