import OrderedRationalPairs.QPair

/-!
  OrderedRationalPairs.Obstruction —
  1. Abstract setoid retraction-obstruction layer (zero Quot, zero axioms).
  2. Main concrete theorem: incommensurability_blocks_retraction for any NoRatSqrt d.
  3. Constructive countability witness: QPair injects into Nat and QRat as a bare set,
     proving order + rational anchoring (not uncountability) drives the 1D collapse obstruction.
  4. Zero-axiom, zero-NatOps NoRatSqrt proofs for d = 2, 3, 30, 33, 110.
  5. Load-bearing negative controls (density_needed, retract_needed, mono_needed).
-/

namespace OrderedRationalPairs

/-! ## Section 1: Abstract setoid retraction-obstruction layer -/

theorem retraction_is_identity
    {Q K : Type}
    (eqQ : Q → Q → Prop) (ltQ : Q → Q → Prop) (leQ : Q → Q → Prop)
    (eqK : K → K → Prop) (ltK : K → K → Prop)
    (ι : Q → K) (f : K → Q)
    (ltQ_not_leQ : ∀ a b : Q, ltQ a b → ¬ leQ b a)
    (leQ_congr_right : ∀ a b c : Q, eqQ b c → leQ a b → leQ a c)
    (leQ_congr_left : ∀ a b c : Q, eqQ a b → leQ a c → leQ b c)
    (ι_lt : ∀ a b : Q, ltQ a b ↔ ltK (ι a) (ι b))
    (trichK : ∀ x y : K, ltK x y ∨ eqK x y ∨ ltK y x)
    (dense : ∀ x y : K, ltK x y → ∃ q : Q, ltK x (ι q) ∧ ltK (ι q) y)
    (mono : ∀ x y : K, ltK x y → leQ (f x) (f y))
    (retract : ∀ q : Q, eqQ (f (ι q)) q) :
    ∀ x : K, eqK (ι (f x)) x := by
  intro x
  match trichK (ι (f x)) x with
  | Or.inl h =>
    let ⟨q, h1, h2⟩ := dense (ι (f x)) x h
    have hle : leQ q (f x) := leQ_congr_left (f (ι q)) q (f x) (retract q) (mono (ι q) x h2)
    have hlt : ltQ (f x) q := (ι_lt (f x) q).mpr h1
    exact False.elim (ltQ_not_leQ (f x) q hlt hle)
  | Or.inr (Or.inl heq) => exact heq
  | Or.inr (Or.inr h) =>
    let ⟨q, h1, h2⟩ := dense x (ι (f x)) h
    have hle : leQ (f x) q := leQ_congr_right (f x) (f (ι q)) q (retract q) (mono x (ι q) h1)
    have hlt : ltQ q (f x) := (ι_lt q (f x)).mpr h2
    exact False.elim (ltQ_not_leQ q (f x) hlt hle)

theorem no_retraction_if_gap
    {Q K : Type}
    (eqQ : Q → Q → Prop) (ltQ : Q → Q → Prop) (leQ : Q → Q → Prop)
    (eqK : K → K → Prop) (ltK : K → K → Prop)
    (ι : Q → K)
    (ltQ_not_leQ : ∀ a b : Q, ltQ a b → ¬ leQ b a)
    (leQ_congr_right : ∀ a b c : Q, eqQ b c → leQ a b → leQ a c)
    (leQ_congr_left : ∀ a b c : Q, eqQ a b → leQ a c → leQ b c)
    (ι_lt : ∀ a b : Q, ltQ a b ↔ ltK (ι a) (ι b))
    (trichK : ∀ x y : K, ltK x y ∨ eqK x y ∨ ltK y x)
    (dense : ∀ x y : K, ltK x y → ∃ q : Q, ltK x (ι q) ∧ ltK (ι q) y)
    (gap : ∃ x : K, ∀ q : Q, ¬ eqK (ι q) x) :
    ¬ ∃ f : K → Q,
        (∀ x y : K, ltK x y → leQ (f x) (f y)) ∧
        (∀ q : Q, eqQ (f (ι q)) q) := by
  intro ⟨f, mono, retract⟩
  let ⟨x, hx⟩ := gap
  exact hx (f x) (retraction_is_identity eqQ ltQ leQ eqK ltK ι f
    ltQ_not_leQ leQ_congr_right leQ_congr_left ι_lt trichK dense mono retract x)

/-! ## Section 2: Main parametric theorem for QPair (any NoRatSqrt d) -/

theorem s_is_gap : ∀ q : QRat, ¬ QPair.eq (QPair.emb q) QPair.s := by
  intro q heq
  have h1 : QRat.eq QRat.zero QRat.one := heq.2
  have hpos : QRat.pos QRat.one := nat_zero_lt_succ 0
  have h0 : QRat.pos QRat.zero := QRat.pos_congr (QRat.eq_symm h1) hpos
  exact natLt_irrefl 0 h0

theorem incommensurability_blocks_retraction {d : Nat} (hd : NoRatSqrt d) :
    ¬ ∃ f : QPair → QRat,
        (∀ x y : QPair, QPair.lt d x y → QRat.le (f x) (f y)) ∧
        (∀ q : QRat, QRat.eq (f (QPair.emb q)) q) :=
  no_retraction_if_gap
    QRat.eq QRat.lt QRat.le QPair.eq (QPair.lt d) QPair.emb
    (fun _ _ h => QRat.not_le_of_lt h)
    (fun a _ _ hbc h => QRat.le_congr (QRat.eq_refl a) hbc h)
    (fun _ _ c hab h => QRat.le_congr hab (QRat.eq_refl c) h)
    (QPair.emb_lt d)
    (QPair.trichotomy hd)
    (QPair.qp_dense hd)
    ⟨QPair.s, s_is_gap⟩

/-! ## Section 3: Explicit constructive countability witness (zero axioms, zero NatOps) -/

def tri : Nat → Nat
  | 0 => 0
  | n + 1 => tri n + (n + 1)

theorem tri_mono : ∀ {a b : Nat}, NatLe a b → NatLe (tri a) (tri b) := by
  intro a b ⟨k, hk⟩
  rw [← hk]
  clear hk
  induction k with
  | zero => exact natLe_refl (tri a)
  | succ k ih =>
    have hstep : NatLe (tri (a + k)) (tri (a + (k + 1))) := ⟨a + k + 1, rfl⟩
    exact natLe_trans ih hstep

def pairNat (a b : Nat) : Nat := tri (a + b) + b

theorem pairNat_lt_of_sum_lt {a1 b1 a2 b2 : Nat} (h : NatLt (a1 + b1) (a2 + b2)) :
    NatLt (pairNat a1 b1) (pairNat a2 b2) := by
  let ⟨k, hk⟩ := h
  have hle1 : NatLe (a1 + b1 + 1) (a2 + b2) := ⟨k, by
    rw [← hk, nat_add_assoc, nat_add_comm 1 k]⟩
  have htri : NatLe (tri (a1 + b1 + 1)) (tri (a2 + b2)) := tri_mono hle1
  have hb_lt : NatLt b1 (a1 + b1 + 1) := ⟨a1, by
    rw [nat_add_comm b1 (a1 + 1), nat_succ_add a1 b1]⟩
  have h1 : NatLt (tri (a1 + b1) + b1) (tri (a1 + b1) + (a1 + b1 + 1)) :=
    nat_add_lt_add_left (tri (a1 + b1)) hb_lt
  have h2 : NatLe (tri (a1 + b1 + 1)) (tri (a2 + b2) + b2) :=
    natLe_trans htri ⟨b2, rfl⟩
  exact natLt_of_lt_of_le h1 h2

theorem pairNat_injective {a1 b1 a2 b2 : Nat} (h : pairNat a1 b1 = pairNat a2 b2) :
    a1 = a2 ∧ b1 = b2 := by
  have hsum : a1 + b1 = a2 + b2 :=
    match nat_trichotomy (a1 + b1) (a2 + b2) with
    | Or.inl hlt =>
      have hbad := pairNat_lt_of_sum_lt hlt
      False.elim (natLt_irrefl (pairNat a2 b2) (h ▸ hbad))
    | Or.inr (Or.inl heq) => heq
    | Or.inr (Or.inr hgt) =>
      have hbad := pairNat_lt_of_sum_lt hgt
      False.elim (natLt_irrefl (pairNat a1 b1) (h.symm ▸ hbad))
  have hb : b1 = b2 := by
    have h' : tri (a1 + b1) + b1 = tri (a2 + b2) + b2 := h
    rw [hsum] at h'
    exact nat_add_left_cancel h'
  have ha : a1 = a2 := by
    rw [hb] at hsum
    exact nat_add_right_cancel hsum
  exact ⟨ha, hb⟩

def encodeDZ (z : DZ) : Nat := pairNat z.p z.m

theorem encodeDZ_injective {x y : DZ} (h : encodeDZ x = encodeDZ y) : x = y := by
  match x, y with
  | ⟨p1, m1⟩, ⟨p2, m2⟩ =>
    have hpair : p1 = p2 ∧ m1 = m2 := pairNat_injective h
    rw [hpair.1, hpair.2]

def encodeQRat (q : QRat) : Nat := pairNat (encodeDZ q.num) q.denPred

theorem encodeQRat_injective {x y : QRat} (h : encodeQRat x = encodeQRat y) : x = y := by
  match x, y with
  | ⟨n1, d1⟩, ⟨n2, d2⟩ =>
    have hpair : encodeDZ n1 = encodeDZ n2 ∧ d1 = d2 := pairNat_injective h
    have hn' : n1 = n2 := encodeDZ_injective hpair.1
    rw [hn', hpair.2]

def encodeQPair (x : QPair) : Nat := pairNat (encodeQRat x.a) (encodeQRat x.b)

theorem encodeQPair_injective {x y : QPair} (h : encodeQPair x = encodeQPair y) : x = y := by
  match x, y with
  | ⟨a1, b1⟩, ⟨a2, b2⟩ =>
    have hpair : encodeQRat a1 = encodeQRat a2 ∧ encodeQRat b1 = encodeQRat b2 := pairNat_injective h
    have ha' : a1 = a2 := encodeQRat_injective hpair.1
    have hb' : b1 = b2 := encodeQRat_injective hpair.2
    rw [ha', hb']

/-- QPair is countable and injects set-theoretically into QRat (even into Nat):
    cardinality never obstructs 1D collapse; order + rational anchoring does. -/
theorem countable_injection_into_QRat :
    ∃ g : QPair → QRat, ∀ x y : QPair, QRat.eq (g x) (g y) → x = y :=
  ⟨fun x => QRat.ofNat (encodeQPair x),
   fun _ _ h => encodeQPair_injective ((QRat.ofNat_eq_iff _ _).mp h)⟩

/-! ## Section 4: Zero-axiom, zero-NatOps NoRatSqrt proofs for d = 2, 3, 30, 33, 110 -/

theorem even_or_odd : ∀ n : Nat, (∃ a : Nat, n = 2 * a) ∨ (∃ a : Nat, n = 2 * a + 1)
  | 0 => Or.inl ⟨0, rfl⟩
  | n + 1 =>
    match even_or_odd n with
    | Or.inl ⟨a, ha⟩ => Or.inr ⟨a, congrArg Nat.succ ha⟩
    | Or.inr ⟨a, ha⟩ => Or.inl ⟨a + 1, by
        rw [ha]
        change (2 * a + 1) + 1 = 2 * a + 2
        rfl⟩

theorem two_mul_ne_two_mul_succ : ∀ u v : Nat, 2 * u ≠ 2 * v + 1
  | 0, v => nat_zero_ne_succ (2 * v)
  | u + 1, 0 => by
    intro h
    have h1 : 2 * u + 1 = 0 := nat_succ_inj h
    exact nat_succ_ne_zero (2 * u) h1
  | u + 1, v + 1 => by
    intro h
    have h1 : 2 * u + 1 = 2 * v + 2 := nat_succ_inj h
    have h2 : 2 * u = 2 * v + 1 := nat_succ_inj h1
    exact two_mul_ne_two_mul_succ u v h2

theorem nat_sq_odd_form (a : Nat) : (2 * a + 1) * (2 * a + 1) = 2 * (2 * (a * a) + 2 * a) + 1 := by
  rw [nat_add_mul (2 * a) 1 (2 * a + 1)]
  rw [nat_mul_add (2 * a) (2 * a) 1, nat_one_mul, nat_mul_one]
  rw [nat_mul_add 2 (2 * (a * a)) (2 * a)]
  have e1 : (2 * a) * (2 * a) = 2 * (2 * (a * a)) := by
    rw [nat_mul_assoc 2 a (2 * a), nat_mul_left_comm a 2 a]
  have e2 : 2 * a + 2 * a = 2 * (2 * a) := by
    change 2 * a + 2 * a = 2 * (2 * a)
    rw [nat_mul_comm 2 (2 * a), nat_mul_succ (2 * a) 1, nat_mul_one]
  rw [e1, ← nat_add_assoc, nat_add_assoc (2 * (2 * (a * a))) (2 * a) (2 * a), e2]

theorem nat_mul_odd_odd_form (k m : Nat) :
    (2 * k + 1) * (2 * m + 1) = 2 * (2 * (k * m) + k + m) + 1 := by
  rw [nat_add_mul (2 * k) 1 (2 * m + 1)]
  rw [nat_mul_add (2 * k) (2 * m) 1, nat_one_mul, nat_mul_one]
  rw [nat_mul_add 2 (2 * (k * m) + k) m, nat_mul_add 2 (2 * (k * m)) k]
  have e1 : (2 * k) * (2 * m) = 2 * (2 * (k * m)) := by
    rw [nat_mul_assoc 2 k (2 * m), nat_mul_left_comm k 2 m]
  rw [e1, ← nat_add_assoc]

theorem noRatSqrt_two_mul_odd (k : Nat) : NoRatSqrt (2 * (2 * k + 1)) := by
  let m := 2 * k + 1
  have hdesc : ∀ q : Nat, NatLt 0 q → ∀ p : Nat, p * p ≠ 2 * m * (q * q) := by
    intro q
    refine nat_strong_ind (fun q => NatLt 0 q → ∀ p : Nat, p * p ≠ 2 * m * (q * q)) ?_ q
    intro q ih hq p heq
    have hp_even : ∃ a : Nat, p = 2 * a :=
      match even_or_odd p with
      | Or.inl h => h
      | Or.inr ⟨a, ha⟩ => by
        rw [ha, nat_sq_odd_form a, nat_mul_assoc 2 m (q * q)] at heq
        exact False.elim (two_mul_ne_two_mul_succ (m * (q * q)) (2 * (a * a) + 2 * a) heq.symm)
    let ⟨a, ha⟩ := hp_even
    have haq : 2 * (a * a) = m * (q * q) := by
      rw [ha] at heq
      have eL : (2 * a) * (2 * a) = 2 * (2 * (a * a)) := by
        rw [nat_mul_assoc 2 a (2 * a), nat_mul_left_comm a 2 a]
      rw [eL, nat_mul_assoc 2 m (q * q)] at heq
      exact nat_mul_left_cancel (nat_zero_lt_succ 1) heq
    have hq_even : ∃ b : Nat, q = 2 * b :=
      match even_or_odd q with
      | Or.inl h => h
      | Or.inr ⟨b, hb⟩ => by
        rw [hb, nat_sq_odd_form b] at haq
        have hodd := nat_mul_odd_odd_form k (2 * (b * b) + 2 * b)
        rw [hodd] at haq
        exact False.elim (two_mul_ne_two_mul_succ (a * a) _ haq)
    let ⟨b, hb⟩ := hq_even
    have hab : a * a = 2 * m * (b * b) := by
      rw [hb] at haq
      have eR : m * ((2 * b) * (2 * b)) = 2 * (2 * m * (b * b)) := by
        have s1 : (2 * b) * (2 * b) = 2 * (2 * (b * b)) := by
          rw [nat_mul_assoc 2 b (2 * b), nat_mul_left_comm b 2 b]
        rw [s1, nat_mul_left_comm m 2 (2 * (b * b)), nat_mul_left_comm m 2 (b * b), ← nat_mul_assoc 2 m (b * b)]
      rw [eR] at haq
      exact nat_mul_left_cancel (nat_zero_lt_succ 1) haq
    have hb_pos : NatLt 0 b := by
      match b with
      | 0 =>
        rw [hb, nat_mul_zero] at hq
        exact False.elim (natLt_irrefl 0 hq)
      | b' + 1 => exact nat_zero_lt_succ b'
    have hb_lt_q : NatLt b q := by
      rw [hb]
      have e2 : 2 * b = b + b := by
        rw [nat_mul_comm 2 b, nat_mul_succ b 1, nat_mul_one]
      rw [e2]
      let ⟨j, hj⟩ := hb_pos
      rw [nat_zero_add] at hj
      exact ⟨j, by rw [hj]⟩
    exact ih b hb_lt_q hb_pos a hab
  intro p q hq
  exact hdesc q hq p

theorem mod3_decomp : ∀ n : Nat,
    (∃ a : Nat, n = 3 * a) ∨ (∃ a : Nat, n = 3 * a + 1) ∨ (∃ a : Nat, n = 3 * a + 2)
  | 0 => Or.inl ⟨0, rfl⟩
  | n + 1 =>
    match mod3_decomp n with
    | Or.inl ⟨a, ha⟩ => Or.inr (Or.inl ⟨a, congrArg Nat.succ ha⟩)
    | Or.inr (Or.inl ⟨a, ha⟩) => Or.inr (Or.inr ⟨a, congrArg Nat.succ ha⟩)
    | Or.inr (Or.inr ⟨a, ha⟩) => Or.inl ⟨a + 1, by
        rw [ha]
        change (3 * a + 2) + 1 = 3 * a + 3
        rfl⟩

theorem three_mul_ne_add1 : ∀ u v : Nat, 3 * u ≠ 3 * v + 1
  | 0, v => nat_zero_ne_succ (3 * v)
  | u + 1, 0 => by
    intro h
    have h1 : 3 * u + 2 = 0 := nat_succ_inj h
    exact nat_succ_ne_zero (3 * u + 1) h1
  | u + 1, v + 1 => by
    intro h
    have h1 : 3 * u + 2 = 3 * v + 3 := nat_succ_inj h
    have h2 : 3 * u + 1 = 3 * v + 2 := nat_succ_inj h1
    have h3 : 3 * u = 3 * v + 1 := nat_succ_inj h2
    exact three_mul_ne_add1 u v h3

theorem three_mul_ne_add2 : ∀ u v : Nat, 3 * u ≠ 3 * v + 2
  | 0, v => nat_zero_ne_succ (3 * v + 1)
  | u + 1, 0 => by
    intro h
    have h1 : 3 * u + 2 = 1 := nat_succ_inj h
    have h2 : 3 * u + 1 = 0 := nat_succ_inj h1
    exact nat_succ_ne_zero (3 * u) h2
  | u + 1, v + 1 => by
    intro h
    have h1 : 3 * u + 2 = 3 * v + 4 := nat_succ_inj h
    have h2 : 3 * u + 1 = 3 * v + 3 := nat_succ_inj h1
    have h3 : 3 * u = 3 * v + 2 := nat_succ_inj h2
    exact three_mul_ne_add2 u v h3

theorem nat_sq_mod3_1 (a : Nat) : (3 * a + 1) * (3 * a + 1) = 3 * (3 * (a * a) + 2 * a) + 1 := by
  rw [nat_add_mul (3 * a) 1 (3 * a + 1)]
  rw [nat_mul_add (3 * a) (3 * a) 1, nat_one_mul, nat_mul_one]
  rw [nat_mul_add 3 (3 * (a * a)) (2 * a)]
  have e1 : (3 * a) * (3 * a) = 3 * (3 * (a * a)) := by
    rw [nat_mul_assoc 3 a (3 * a), nat_mul_left_comm a 3 a]
  have e2 : 3 * a + 3 * a = 3 * (2 * a) := by
    rw [← nat_mul_add 3 a a]
    have ea : a + a = 2 * a := by rw [nat_mul_comm 2 a, nat_mul_succ a 1, nat_mul_one]
    rw [ea]
  rw [e1, ← nat_add_assoc, nat_add_assoc (3 * (3 * (a * a))) (3 * a) (3 * a), e2]

theorem nat_sq_mod3_2 (a : Nat) : (3 * a + 2) * (3 * a + 2) = 3 * (3 * (a * a) + 4 * a + 1) + 1 := by
  rw [nat_add_mul (3 * a) 2 (3 * a + 2)]
  rw [nat_mul_add (3 * a) (3 * a) 2, nat_mul_add 2 (3 * a) 2]
  have e1 : (3 * a) * (3 * a) = 3 * (3 * (a * a)) := by
    rw [nat_mul_assoc 3 a (3 * a), nat_mul_left_comm a 3 a]
  have e2 : (3 * a) * 2 + 2 * (3 * a) = 3 * (4 * a) := by
    rw [nat_mul_comm (3 * a) 2, nat_mul_left_comm 2 3 a, ← nat_mul_add 3 (2 * a) (2 * a)]
    have e4 : 2 * a + 2 * a = 4 * a := by
      rw [← nat_add_mul 2 2 a]
    rw [e4]
  rw [e1, nat_mul_add 3 (3 * (a * a) + 4 * a) 1, nat_mul_add 3 (3 * (a * a)) (4 * a)]
  rw [nat_mul_one 3]
  rw [← nat_add_assoc (3 * (3 * (a * a)) + (3 * a) * 2) (2 * (3 * a)) (2 * 2)]
  rw [nat_add_assoc (3 * (3 * (a * a))) ((3 * a) * 2) (2 * (3 * a)), e2]

theorem nat_mul_mod3_r_1 (k r m : Nat) :
    (3 * k + r) * (3 * m + 1) = 3 * (3 * (k * m) + k + r * m) + r := by
  rw [nat_add_mul (3 * k) r (3 * m + 1)]
  rw [nat_mul_add (3 * k) (3 * m) 1, nat_mul_add r (3 * m) 1, nat_mul_one, nat_mul_one]
  have e1 : (3 * k) * (3 * m) = 3 * (3 * (k * m)) := by
    rw [nat_mul_assoc 3 k (3 * m), nat_mul_left_comm k 3 m]
  have e2 : r * (3 * m) = 3 * (r * m) := nat_mul_left_comm r 3 m
  rw [e1, e2, nat_mul_add 3 (3 * (k * m) + k) (r * m), nat_mul_add 3 (3 * (k * m)) k]
  rw [← nat_add_assoc]

theorem noRatSqrt_three_mul_non3 (k r : Nat) (hr : r = 1 ∨ r = 2) : NoRatSqrt (3 * (3 * k + r)) := by
  let m := 3 * k + r
  have hdesc : ∀ q : Nat, NatLt 0 q → ∀ p : Nat, p * p ≠ 3 * m * (q * q) := by
    intro q
    refine nat_strong_ind (fun q => NatLt 0 q → ∀ p : Nat, p * p ≠ 3 * m * (q * q)) ?_ q
    intro q ih hq p heq
    have hp_div3 : ∃ a : Nat, p = 3 * a :=
      match mod3_decomp p with
      | Or.inl h => h
      | Or.inr (Or.inl ⟨a, ha⟩) => by
        rw [ha, nat_sq_mod3_1 a, nat_mul_assoc 3 m (q * q)] at heq
        exact False.elim (three_mul_ne_add1 (m * (q * q)) (3 * (a * a) + 2 * a) heq.symm)
      | Or.inr (Or.inr ⟨a, ha⟩) => by
        rw [ha, nat_sq_mod3_2 a, nat_mul_assoc 3 m (q * q)] at heq
        exact False.elim (three_mul_ne_add1 (m * (q * q)) (3 * (a * a) + 4 * a + 1) heq.symm)
    let ⟨a, ha⟩ := hp_div3
    have haq : 3 * (a * a) = m * (q * q) := by
      rw [ha] at heq
      have eL : (3 * a) * (3 * a) = 3 * (3 * (a * a)) := by
        rw [nat_mul_assoc 3 a (3 * a), nat_mul_left_comm a 3 a]
      rw [eL, nat_mul_assoc 3 m (q * q)] at heq
      exact nat_mul_left_cancel (nat_zero_lt_succ 2) heq
    have hq_div3 : ∃ b : Nat, q = 3 * b :=
      match mod3_decomp q with
      | Or.inl h => h
      | Or.inr (Or.inl ⟨b, hb⟩) => by
        rw [hb, nat_sq_mod3_1 b, nat_mul_mod3_r_1 k r (3 * (b * b) + 2 * b)] at haq
        match hr with
        | Or.inl hr1 =>
          rw [hr1] at haq
          exact False.elim (three_mul_ne_add1 (a * a) _ haq)
        | Or.inr hr2 =>
          rw [hr2] at haq
          exact False.elim (three_mul_ne_add2 (a * a) _ haq)
      | Or.inr (Or.inr ⟨b, hb⟩) => by
        rw [hb, nat_sq_mod3_2 b, nat_mul_mod3_r_1 k r (3 * (b * b) + 4 * b + 1)] at haq
        match hr with
        | Or.inl hr1 =>
          rw [hr1] at haq
          exact False.elim (three_mul_ne_add1 (a * a) _ haq)
        | Or.inr hr2 =>
          rw [hr2] at haq
          exact False.elim (three_mul_ne_add2 (a * a) _ haq)
    let ⟨b, hb⟩ := hq_div3
    have hab : a * a = 3 * m * (b * b) := by
      rw [hb] at haq
      have eR : m * ((3 * b) * (3 * b)) = 3 * (3 * m * (b * b)) := by
        have s1 : (3 * b) * (3 * b) = 3 * (3 * (b * b)) := by
          rw [nat_mul_assoc 3 b (3 * b), nat_mul_left_comm b 3 b]
        rw [s1, nat_mul_left_comm m 3 (3 * (b * b)), nat_mul_left_comm m 3 (b * b), ← nat_mul_assoc 3 m (b * b)]
      rw [eR] at haq
      exact nat_mul_left_cancel (nat_zero_lt_succ 2) haq
    have hb_pos : NatLt 0 b := by
      match b with
      | 0 =>
        rw [hb, nat_mul_zero] at hq
        exact False.elim (natLt_irrefl 0 hq)
      | b' + 1 => exact nat_zero_lt_succ b'
    have hb_lt_q : NatLt b q := by
      rw [hb]
      have e3 : 3 * b = b + (b + b) := by
        rw [nat_mul_comm 3 b, nat_mul_succ b 2, nat_mul_succ b 1, nat_mul_one, nat_add_assoc]
      rw [e3]
      let ⟨j, hj⟩ := hb_pos
      rw [nat_zero_add] at hj
      exact ⟨b + j, by rw [nat_add_assoc b j 1, hj]⟩
    exact ih b hb_lt_q hb_pos a hab
  intro p q hq
  exact hdesc q hq p

theorem noRatSqrt_2 : NoRatSqrt 2 := noRatSqrt_two_mul_odd 0
theorem noRatSqrt_3 : NoRatSqrt 3 := noRatSqrt_three_mul_non3 0 1 (Or.inl rfl)
theorem noRatSqrt_30 : NoRatSqrt 30 := noRatSqrt_two_mul_odd 7
theorem noRatSqrt_33 : NoRatSqrt 33 := noRatSqrt_three_mul_non3 3 2 (Or.inr rfl)
theorem noRatSqrt_110 : NoRatSqrt 110 := noRatSqrt_two_mul_odd 27

theorem no_order_retraction_Qsqrt2 :
    ¬ ∃ f : QPair → QRat,
        (∀ x y : QPair, QPair.lt 2 x y → QRat.le (f x) (f y)) ∧
        (∀ q : QRat, QRat.eq (f (QPair.emb q)) q) :=
  incommensurability_blocks_retraction noRatSqrt_2

theorem no_order_retraction_Qsqrt3 :
    ¬ ∃ f : QPair → QRat,
        (∀ x y : QPair, QPair.lt 3 x y → QRat.le (f x) (f y)) ∧
        (∀ q : QRat, QRat.eq (f (QPair.emb q)) q) :=
  incommensurability_blocks_retraction noRatSqrt_3

theorem no_order_retraction_Qsqrt30 :
    ¬ ∃ f : QPair → QRat,
        (∀ x y : QPair, QPair.lt 30 x y → QRat.le (f x) (f y)) ∧
        (∀ q : QRat, QRat.eq (f (QPair.emb q)) q) :=
  incommensurability_blocks_retraction noRatSqrt_30

theorem no_order_retraction_Qsqrt33 :
    ¬ ∃ f : QPair → QRat,
        (∀ x y : QPair, QPair.lt 33 x y → QRat.le (f x) (f y)) ∧
        (∀ q : QRat, QRat.eq (f (QPair.emb q)) q) :=
  incommensurability_blocks_retraction noRatSqrt_33

theorem no_order_retraction_Qsqrt110 :
    ¬ ∃ f : QPair → QRat,
        (∀ x y : QPair, QPair.lt 110 x y → QRat.le (f x) (f y)) ∧
        (∀ q : QRat, QRat.eq (f (QPair.emb q)) q) :=
  incommensurability_blocks_retraction noRatSqrt_110

/-! ## Section 5: Load-bearing negative controls (every hypothesis is necessary) -/

def halfNat : Nat → Nat
  | 0 => 0
  | 1 => 0
  | n + 2 => halfNat n + 1

theorem halfNat_double : ∀ n : Nat, halfNat (2 * n) = n
  | 0 => rfl
  | n + 1 => by
    change halfNat (2 * n + 2) = n + 1
    exact congrArg Nat.succ (halfNat_double n)

theorem halfNat_le_succ : ∀ n : Nat, NatLe (halfNat n) (halfNat (n + 1))
  | 0 => natLe_refl 0
  | 1 => ⟨1, rfl⟩
  | n + 2 =>
    let ⟨k, hk⟩ := halfNat_le_succ n
    ⟨k, Eq.trans (nat_succ_add (halfNat n) k) (congrArg Nat.succ hk)⟩

theorem halfNat_mono : ∀ {a b : Nat}, NatLe a b → NatLe (halfNat a) (halfNat b) := by
  intro a b ⟨k, hk⟩
  rw [← hk]
  clear hk
  induction k with
  | zero => exact natLe_refl (halfNat a)
  | succ k ih => exact natLe_trans ih (halfNat_le_succ (a + k))

/-- Negative control 1 (density is load-bearing): without density, an order-preserving
    retraction exists even when there is a genuine gap (1 is not in the image of 2*n). -/
theorem density_needed :
    (∃ g : Nat, ∀ q : Nat, 2 * q ≠ g) ∧
    (∃ f : Nat → Nat, (∀ x y : Nat, NatLt x y → NatLe (f x) (f y)) ∧ (∀ q : Nat, f (2 * q) = q)) :=
  ⟨⟨1, fun q => two_mul_ne_two_mul_succ q 0⟩,
   ⟨halfNat, fun _ _ h => halfNat_mono (natLe_of_lt h), halfNat_double⟩⟩

/-- Negative control 2 (rational anchoring is load-bearing): dropping `retract` allows
    a monotone map QPair → QRat (constant 0). -/
theorem retract_needed (d : Nat) :
    ∃ f : QPair → QRat, ∀ x y : QPair, QPair.lt d x y → QRat.le (f x) (f y) :=
  ⟨fun _ => QRat.zero, fun _ _ _ => QRat.le_refl QRat.zero⟩

/-- Negative control 3 (monotonicity is load-bearing): dropping `mono` allows
    a rational-anchored retraction QPair → QRat (projection onto the first coordinate). -/
theorem mono_needed :
    ∃ f : QPair → QRat, ∀ q : QRat, QRat.eq (f (QPair.emb q)) q :=
  ⟨fun x => x.a, fun q => QRat.eq_refl q⟩

end OrderedRationalPairs
