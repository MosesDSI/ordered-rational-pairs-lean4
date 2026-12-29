import OrderedRationalPairs.Obstruction
import OrderedRationalPairs.QQuad

/-!
  OrderedRationalPairs.BiquadraticObstruction —
  1. Non-collapsibility from 4D Q(sqrt(d1), sqrt(d2)) down to 2D Q(sqrt(d1)),
     2D Q(sqrt(d2)), and 1D Q for any independent pair IndepPair d1 d2.
  2. Explicit 4D countability witnesses: QQuad injects into Nat, QRat, and QPair
     as a bare set, proving order + subfield anchoring drives 4D -> 2D/1D obstruction.
  3. Zero-axiom IndepPair instances for (30, 33) (live Wave-Trap carrier) and (2, 3),
     plus kernel-certified N4 exact order decidability on Q(sqrt(30), sqrt(33)).
  4. Load-bearing 4D -> 2D negative controls (quad_retract_needed, quad_mono_needed).
  Zero Mathlib, zero axioms, zero NatOps, zero Quot, zero macros.
-/

namespace OrderedRationalPairs

/-! ## Section 1: Parametric 4D -> 2D and 4D -> 1D retraction obstructions -/

theorem s2_is_gap_over_qpair1 : ∀ u : QPair, ¬ QQuad.eq (QQuad.emb1 u) QQuad.s2 := by
  intro u heq
  have h1 : QPair.eq QPair.zero QPair.one := heq.2
  exact QPair.pos_not_zero 2 QPair.one (QPair.pos_one 2) (QPair.eq_symm h1)

theorem s1_is_gap_over_qpair2 : ∀ w : QPair, ¬ QQuad.eq (QQuad.emb2 w) QQuad.s1 := by
  intro w heq
  have h1 : QRat.eq QRat.zero QRat.one := heq.1.2
  have h0 : QRat.pos QRat.zero := QRat.pos_congr (QRat.eq_symm h1) (nat_zero_lt_succ 0)
  exact natLt_irrefl 0 h0

theorem s1_is_gap_over_qrat : ∀ q : QRat, ¬ QQuad.eq (QQuad.embQ q) QQuad.s1 := by
  intro q heq
  have h1 : QRat.eq QRat.zero QRat.one := heq.1.2
  have h0 : QRat.pos QRat.zero := QRat.pos_congr (QRat.eq_symm h1) (nat_zero_lt_succ 0)
  exact natLt_irrefl 0 h0

/-- No order-preserving Q(sqrt(d1))-anchored retraction exists from Q(sqrt(d1), sqrt(d2)) -> Q(sqrt(d1)). -/
theorem no_order_retraction_4D_to_2D_left {d1 d2 : Nat} (hi : IndepPair d1 d2) :
    ¬ ∃ f : QQuad → QPair,
        (∀ x y : QQuad, QQuad.lt d1 d2 x y → QPair.le d1 (f x) (f y)) ∧
        (∀ u : QPair, QPair.eq (f (QQuad.emb1 u)) u) :=
  no_retraction_if_gap
    QPair.eq (QPair.lt d1) (QPair.le d1) QQuad.eq (QQuad.lt d1 d2) QQuad.emb1
    (fun _ _ h => QPair.not_le_of_lt hi.hd1 h)
    (fun a _ _ hbc h => QPair.le_congr d1 (QPair.eq_refl a) hbc h)
    (fun _ _ c hab h => QPair.le_congr d1 hab (QPair.eq_refl c) h)
    (QQuad.emb1_lt d1 d2)
    (QQuad.trichotomy hi)
    (QQuad.qq_dense_qpair1 hi)
    ⟨QQuad.s2, s2_is_gap_over_qpair1⟩

/-- No order-preserving Q(sqrt(d2))-anchored retraction exists from Q(sqrt(d1), sqrt(d2)) -> Q(sqrt(d2)). -/
theorem no_order_retraction_4D_to_2D_right {d1 d2 : Nat} (hi : IndepPair d1 d2) :
    ¬ ∃ f : QQuad → QPair,
        (∀ x y : QQuad, QQuad.lt d1 d2 x y → QPair.le d2 (f x) (f y)) ∧
        (∀ w : QPair, QPair.eq (f (QQuad.emb2 w)) w) :=
  no_retraction_if_gap
    QPair.eq (QPair.lt d2) (QPair.le d2) QQuad.eq (QQuad.lt d1 d2) QQuad.emb2
    (fun _ _ h => QPair.not_le_of_lt hi.hd2 h)
    (fun a _ _ hbc h => QPair.le_congr d2 (QPair.eq_refl a) hbc h)
    (fun _ _ c hab h => QPair.le_congr d2 hab (QPair.eq_refl c) h)
    (QQuad.emb2_lt d1 d2)
    (QQuad.trichotomy hi)
    (QQuad.qq_dense_qpair2 hi)
    ⟨QQuad.s1, s1_is_gap_over_qpair2⟩

/-- No order-preserving Q-anchored retraction exists from Q(sqrt(d1), sqrt(d2)) -> Q. -/
theorem no_order_retraction_4D_to_1D {d1 d2 : Nat} (hi : IndepPair d1 d2) :
    ¬ ∃ f : QQuad → QRat,
        (∀ x y : QQuad, QQuad.lt d1 d2 x y → QRat.le (f x) (f y)) ∧
        (∀ q : QRat, QRat.eq (f (QQuad.embQ q)) q) :=
  no_retraction_if_gap
    QRat.eq QRat.lt QRat.le QQuad.eq (QQuad.lt d1 d2) QQuad.embQ
    (fun _ _ h => QRat.not_le_of_lt h)
    (fun a _ _ hbc h => QRat.le_congr (QRat.eq_refl a) hbc h)
    (fun _ _ c hab h => QRat.le_congr hab (QRat.eq_refl c) h)
    (QQuad.embQ_lt d1 d2)
    (QQuad.trichotomy hi)
    (QQuad.qq_dense_qrat hi)
    ⟨QQuad.s1, s1_is_gap_over_qrat⟩

/-! ## Section 2: Explicit 4D countability witnesses (zero axioms, zero NatOps) -/

def encodeQQuad (x : QQuad) : Nat := pairNat (encodeQPair x.u) (encodeQPair x.v)

theorem encodeQQuad_injective {x y : QQuad} (h : encodeQQuad x = encodeQQuad y) : x = y := by
  match x, y with
  | ⟨u1, v1⟩, ⟨u2, v2⟩ =>
    have hpair : encodeQPair u1 = encodeQPair u2 ∧ encodeQPair v1 = encodeQPair v2 := pairNat_injective h
    have hu : u1 = u2 := encodeQPair_injective hpair.1
    have hv : v1 = v2 := encodeQPair_injective hpair.2
    rw [hu, hv]

theorem countable_injection_4D_into_QRat :
    ∃ g : QQuad → QRat, ∀ x y : QQuad, QRat.eq (g x) (g y) → x = y :=
  ⟨fun x => QRat.ofNat (encodeQQuad x),
   fun _ _ h => encodeQQuad_injective ((QRat.ofNat_eq_iff _ _).mp h)⟩

theorem countable_injection_4D_into_QPair :
    ∃ g : QQuad → QPair, ∀ x y : QQuad, QPair.eq (g x) (g y) → x = y :=
  ⟨fun x => QPair.emb (QRat.ofNat (encodeQQuad x)),
   fun _ _ h => encodeQQuad_injective ((QRat.ofNat_eq_iff _ _).mp h.1)⟩

/-! ## Section 3: Zero-axiom IndepPair instances for (30, 33) and (2, 3) & N4 decidability -/

theorem noRatSqrt_6 : NoRatSqrt (2 * 3) := noRatSqrt_two_mul_odd 1

theorem noRatSqrt_990 : NoRatSqrt (30 * 33) := by
  intro p q hq heq
  have h990 : 30 * 33 * (q * q) = 110 * ((3 * q) * (3 * q)) := by
    have e1 : (3 * q) * (3 * q) = 9 * (q * q) := by
      rw [nat_mul_assoc 3 q (3 * q), nat_mul_left_comm q 3 q, ← nat_mul_assoc 3 3 (q * q)]
    rw [e1, ← nat_mul_assoc 110 9 (q * q)]
  rw [h990] at heq
  exact noRatSqrt_110 p (3 * q) (nat_mul_pos (nat_zero_lt_succ 2) hq) heq

theorem indepPair_2_3 : IndepPair 2 3 := ⟨noRatSqrt_2, noRatSqrt_3, noRatSqrt_6⟩

theorem indepPair_30_33 : IndepPair 30 33 := ⟨noRatSqrt_30, noRatSqrt_33, noRatSqrt_990⟩

/-- Exact kernel-verified N4 decision procedure for Q(sqrt(30), sqrt(33)). -/
theorem n4_decidable_lt_30_33 (x y : QQuad) :
    QQuad.ltBool 30 33 x y = true ↔ QQuad.lt 30 33 x y :=
  QQuad.ltBool_true_iff noRatSqrt_30 33 x y

theorem n4_decidable_le_30_33 (x y : QQuad) :
    QQuad.ltBool 30 33 x y = false ↔ QQuad.le 30 33 y x :=
  QQuad.ltBool_false_iff indepPair_30_33 x y

/-- Concrete carrier ordering witness: sqrt(30) < sqrt(33) in Q(sqrt(30), sqrt(33)),
    decided cleanly by QQuad.ltBool 30 33 s1 s2 = true. -/
theorem sqrt30_lt_sqrt33 : QQuad.lt 30 33 QQuad.s1 QQuad.s2 :=
  (n4_decidable_lt_30_33 QQuad.s1 QQuad.s2).mp rfl

/-- Concrete cross-term identity for (30, 33): (sqrt(30) * sqrt(33))^2 = 990 = (3 * sqrt(110))^2. -/
theorem s12_sq_990 : QQuad.eq (QQuad.mul 30 33 QQuad.s12 QQuad.s12) (QQuad.embQ (QRat.ofNat 990)) :=
  QQuad.s12_mul_s12 30 33

theorem no_order_retraction_Qsqrt30_33_to_Qsqrt30 :
    ¬ ∃ f : QQuad → QPair,
        (∀ x y : QQuad, QQuad.lt 30 33 x y → QPair.le 30 (f x) (f y)) ∧
        (∀ u : QPair, QPair.eq (f (QQuad.emb1 u)) u) :=
  no_order_retraction_4D_to_2D_left indepPair_30_33

theorem no_order_retraction_Qsqrt30_33_to_Qsqrt33 :
    ¬ ∃ f : QQuad → QPair,
        (∀ x y : QQuad, QQuad.lt 30 33 x y → QPair.le 33 (f x) (f y)) ∧
        (∀ w : QPair, QPair.eq (f (QQuad.emb2 w)) w) :=
  no_order_retraction_4D_to_2D_right indepPair_30_33

theorem no_order_retraction_Qsqrt30_33_to_Q :
    ¬ ∃ f : QQuad → QRat,
        (∀ x y : QQuad, QQuad.lt 30 33 x y → QRat.le (f x) (f y)) ∧
        (∀ q : QRat, QRat.eq (f (QQuad.embQ q)) q) :=
  no_order_retraction_4D_to_1D indepPair_30_33

theorem no_order_retraction_Qsqrt2_3_to_Qsqrt2 :
    ¬ ∃ f : QQuad → QPair,
        (∀ x y : QQuad, QQuad.lt 2 3 x y → QPair.le 2 (f x) (f y)) ∧
        (∀ u : QPair, QPair.eq (f (QQuad.emb1 u)) u) :=
  no_order_retraction_4D_to_2D_left indepPair_2_3

theorem no_order_retraction_Qsqrt2_3_to_Qsqrt3 :
    ¬ ∃ f : QQuad → QPair,
        (∀ x y : QQuad, QQuad.lt 2 3 x y → QPair.le 3 (f x) (f y)) ∧
        (∀ w : QPair, QPair.eq (f (QQuad.emb2 w)) w) :=
  no_order_retraction_4D_to_2D_right indepPair_2_3

theorem no_order_retraction_Qsqrt2_3_to_Q :
    ¬ ∃ f : QQuad → QRat,
        (∀ x y : QQuad, QQuad.lt 2 3 x y → QRat.le (f x) (f y)) ∧
        (∀ q : QRat, QRat.eq (f (QQuad.embQ q)) q) :=
  no_order_retraction_4D_to_1D indepPair_2_3

/-! ## Section 4: Load-bearing 4D -> 2D negative controls -/

/-- Negative control (anchoring is load-bearing for 4D -> 2D): dropping subfield anchoring
    allows a monotone map QQuad -> QPair (constant zero). -/
theorem quad_retract_needed (d1 d2 : Nat) :
    ∃ f : QQuad → QPair, ∀ x y : QQuad, QQuad.lt d1 d2 x y → QPair.le d1 (f x) (f y) :=
  ⟨fun _ => QPair.zero, fun _ _ _ => QPair.le_refl d1 QPair.zero⟩

/-- Negative control (monotonicity is load-bearing for 4D -> 2D): dropping monotonicity
    allows a Q(sqrt(d1))-anchored retraction QQuad -> QPair (projection x.u). -/
theorem quad_mono_needed :
    ∃ f : QQuad → QPair, ∀ u : QPair, QPair.eq (f (QQuad.emb1 u)) u :=
  ⟨fun x => x.u, fun u => QPair.eq_refl u⟩

end OrderedRationalPairs
