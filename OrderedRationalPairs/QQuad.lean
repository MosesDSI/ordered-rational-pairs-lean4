import OrderedRationalPairs.QPair

/-!
  OrderedRationalPairs.QQuad —
  1. Ordered-field & exact Bool decidability helpers on QPair (without modifying QPair.lean).
  2. Independence predicate IndepPair d1 d2 and lift NoRatSqrt -> NoQPairSqrt.
  3. 4-component biquadratic ordered field QQuad = Q(sqrt(d1), sqrt(d2)) as pairs u + v*sqrt(d2)
     over QPair (d1), with full field laws, norm/inverse, total order Pos, exact Bool decision
     procedure (N4), and constructive density over both QPair and QRat.
  4. Zero-axiom V4 Galois automorphisms (sigma, tau, Phantom Middle pi fixing sqrt(d1*d2)).
  Zero Mathlib, zero axioms, zero NatOps, zero Quot, zero macros.
-/

namespace OrderedRationalPairs

/-! ## Section 1: Additional QPair ordered-field & exact decidability helpers -/

namespace QPair

theorem mul_left_comm (d : Nat) (a b c : QPair) :
    eq (mul d a (mul d b c)) (mul d b (mul d a c)) :=
  eq_trans (eq_symm (mul_assoc d a b c))
    (eq_trans (mul_congr d (mul_comm d a b) (eq_refl c)) (mul_assoc d b a c))

theorem mul_right_comm (d : Nat) (a b c : QPair) :
    eq (mul d (mul d a b) c) (mul d (mul d a c) b) :=
  eq_trans (mul_assoc d a b c)
    (eq_trans (mul_congr d (eq_refl a) (mul_comm d b c)) (eq_symm (mul_assoc d a c b)))

theorem mul_mul_mul_comm (d : Nat) (a b c e : QPair) :
    eq (mul d (mul d a b) (mul d c e)) (mul d (mul d a c) (mul d b e)) :=
  eq_trans (mul_assoc d a b (mul d c e))
    (eq_trans (mul_congr d (eq_refl a) (mul_left_comm d b c e))
      (eq_symm (mul_assoc d a c (mul d b e))))

theorem add_left_comm (a b c : QPair) :
    eq (add a (add b c)) (add b (add a c)) :=
  eq_trans (eq_symm (add_assoc a b c))
    (eq_trans (add_congr (add_comm a b) (eq_refl c)) (add_assoc b a c))

theorem add_add_add_comm (a b c e : QPair) :
    eq (add (add a b) (add c e)) (add (add a c) (add b e)) :=
  eq_trans (add_assoc a b (add c e))
    (eq_trans (add_congr (eq_refl a) (add_left_comm b c e))
      (eq_symm (add_assoc a c (add b e))))

theorem neg_mul_left (d : Nat) (x y : QPair) : eq (mul d (neg x) y) (neg (mul d x y)) :=
  eq_trans (mul_comm d (neg x) y)
    (eq_trans (mul_neg_right d y x) (neg_congr (mul_comm d y x)))

theorem neg_mul_neg (d : Nat) (x y : QPair) : eq (mul d (neg x) (neg y)) (mul d x y) :=
  eq_trans (neg_mul_left d x (neg y)) (eq_trans (neg_congr (mul_neg_right d x y)) (eq_refl _))

theorem mul_sub (d : Nat) (x y z : QPair) : eq (mul d x (sub y z)) (sub (mul d x y) (mul d x z)) :=
  eq_trans (mul_add d x y (neg z)) (add_congr (eq_refl _) (mul_neg_right d x z))

theorem sub_mul (d : Nat) (x y z : QPair) : eq (mul d (sub x y) z) (sub (mul d x z) (mul d y z)) :=
  eq_trans (add_mul d x (neg y) z) (add_congr (eq_refl _) (neg_mul_left d y z))

theorem sub_add_cancel (x y : QPair) : eq (add (sub x y) y) x :=
  ⟨QRat.sub_add_cancel x.a y.a, QRat.sub_add_cancel x.b y.b⟩

theorem add_sub_cancel (x y : QPair) : eq (sub (add x y) y) x :=
  ⟨QRat.add_sub_cancel x.a y.a, QRat.add_sub_cancel x.b y.b⟩

theorem sub_cancel_mid (a b c : QPair) : eq (add (sub a b) (sub b c)) (sub a c) :=
  ⟨qrat_sub_cancel_mid a.a b.a c.a, qrat_sub_cancel_mid a.b b.b c.b⟩

theorem neg_sub (a b : QPair) : eq (neg (sub a b)) (sub b a) :=
  ⟨qrat_neg_sub a.a b.a, qrat_neg_sub a.b b.b⟩

theorem two_mul (d : Nat) (a : QPair) : eq (mul d (emb (QRat.ofNat 2)) a) (add a a) := by
  have h2 : eq (emb (QRat.ofNat 2)) (emb (QRat.add QRat.one QRat.one)) :=
    ⟨QRat.ofNat_add 1 1, QRat.eq_refl QRat.zero⟩
  exact eq_trans (mul_congr d h2 (eq_refl a))
    (eq_trans (mul_congr d (emb_add QRat.one QRat.one) (eq_refl a))
      (eq_trans (add_mul d one one a) (add_congr (one_mul d a) (one_mul d a))))

theorem sq_add (d : Nat) (a b : QPair) :
    eq (mul d (add a b) (add a b))
       (add (add (mul d a a) (mul d (emb (QRat.ofNat 2)) (mul d a b))) (mul d b b)) := by
  have s1 := add_mul d a b (add a b)
  have s2 := add_congr (mul_add d a a b) (mul_add d b a b)
  have s3 := eq_trans (eq_trans s1 s2)
    (add_assoc (mul d a a) (mul d a b) (add (mul d b a) (mul d b b)))
  have s4 := eq_trans s3
    (add_congr (eq_refl (mul d a a))
      (eq_trans (eq_symm (add_assoc (mul d a b) (mul d b a) (mul d b b)))
        (add_congr
          (eq_trans (add_congr (eq_refl (mul d a b)) (mul_comm d b a))
            (eq_symm (two_mul d (mul d a b))))
          (eq_refl (mul d b b)))))
  exact eq_trans s4 (eq_symm (add_assoc (mul d a a) (mul d (emb (QRat.ofNat 2)) (mul d a b)) (mul d b b)))

def nonneg (d : Nat) (x : QPair) : Prop := Pos d x ∨ eq x zero

theorem pos_iff_zero_lt (d : Nat) (x : QPair) : Pos d x ↔ lt d zero x := by
  have heq : eq (sub x zero) x := add_zero x
  exact ⟨fun h => pos_congr d (eq_symm heq) h, fun h => pos_congr d heq h⟩

theorem nonneg_iff_zero_le (d : Nat) (x : QPair) : nonneg d x ↔ le d zero x := by
  constructor
  · intro h
    match h with
    | Or.inl hp => exact Or.inl ((pos_iff_zero_lt d x).mp hp)
    | Or.inr h0 => exact Or.inr (eq_symm h0)
  · intro h
    match h with
    | Or.inl hlt => exact Or.inl ((pos_iff_zero_lt d x).mpr hlt)
    | Or.inr h0 => exact Or.inr (eq_symm h0)

theorem nonneg_congr (d : Nat) {x y : QPair} (h : eq x y) (hx : nonneg d x) : nonneg d y :=
  match hx with
  | Or.inl hp => Or.inl (pos_congr d h hp)
  | Or.inr h0 => Or.inr (eq_trans (eq_symm h) h0)

theorem nonneg_of_pos (d : Nat) {x : QPair} (h : Pos d x) : nonneg d x := Or.inl h

theorem nonneg_zero (d : Nat) : nonneg d zero := Or.inr (eq_refl zero)

theorem pos_one (d : Nat) : Pos d one :=
  Or.inl ⟨natLe_of_lt (nat_zero_lt_succ 0), natLe_refl 0, Or.inl (nat_zero_lt_succ 0)⟩

theorem pos_emb_iff (d : Nat) (q : QRat) : Pos d (emb q) ↔ QRat.pos q := by
  constructor
  · intro h
    have hlt : lt d (emb QRat.zero) (emb q) := (pos_iff_zero_lt d (emb q)).mp h
    exact (QRat.pos_iff_zero_lt q).mpr ((emb_lt d QRat.zero q).mpr hlt)
  · intro h
    exact (pos_iff_zero_lt d (emb q)).mpr ((emb_lt d QRat.zero q).mp ((QRat.pos_iff_zero_lt q).mp h))

theorem nonneg_emb_of_nonneg (d : Nat) {q : QRat} (hq : QRat.nonneg q) : nonneg d (emb q) :=
  match QRat.trichotomy QRat.zero q with
  | Or.inl hlt => Or.inl ((pos_emb_iff d q).mpr ((QRat.pos_iff_zero_lt q).mpr hlt))
  | Or.inr (Or.inl h0) => Or.inr ⟨QRat.eq_symm h0, QRat.eq_refl QRat.zero⟩
  | Or.inr (Or.inr hgt) => False.elim (QRat.not_le_of_lt hgt ((QRat.nonneg_iff_zero_le q).mp hq))

theorem neg_pos_iff (d : Nat) (x : QPair) : Pos d (neg x) ↔ lt d x zero := by
  have heq : eq (sub zero x) (neg x) := zero_add (neg x)
  exact ⟨fun h => pos_congr d (eq_symm heq) h, fun h => pos_congr d heq h⟩

theorem neg_lt_neg_iff (d : Nat) (x y : QPair) : lt d (neg y) (neg x) ↔ lt d x y := by
  have heq : eq (sub (neg x) (neg y)) (sub y x) := add_comm (neg x) y
  exact ⟨fun h => pos_congr d heq h, fun h => pos_congr d (eq_symm heq) h⟩

theorem le_refl (d : Nat) (x : QPair) : le d x x := Or.inr (eq_refl x)

theorem le_of_lt (d : Nat) {x y : QPair} (h : lt d x y) : le d x y := Or.inl h

theorem le_of_eq (d : Nat) {x y : QPair} (h : eq x y) : le d x y := Or.inr h

theorem not_le_of_lt {d : Nat} (hd : NoRatSqrt d) {x y : QPair} (h : lt d x y) : ¬ le d y x := by
  intro hle
  match hle with
  | Or.inl hyx => exact lt_irrefl d x (lt_trans hd h hyx)
  | Or.inr heq => exact lt_irrefl d y (lt_congr d (eq_symm heq) (eq_refl y) h)

theorem lt_of_lt_of_le {d : Nat} (hd : NoRatSqrt d) {x y z : QPair}
    (h1 : lt d x y) (h2 : le d y z) : lt d x z :=
  match h2 with
  | Or.inl hlt => lt_trans hd h1 hlt
  | Or.inr heq => lt_congr d (eq_refl x) heq h1

theorem lt_of_le_of_lt {d : Nat} (hd : NoRatSqrt d) {x y z : QPair}
    (h1 : le d x y) (h2 : lt d y z) : lt d x z :=
  match h1 with
  | Or.inl hlt => lt_trans hd hlt h2
  | Or.inr heq => lt_congr d (eq_symm heq) (eq_refl z) h2

theorem le_trans {d : Nat} (hd : NoRatSqrt d) {x y z : QPair}
    (h1 : le d x y) (h2 : le d y z) : le d x z :=
  match h1 with
  | Or.inl hlt => Or.inl (lt_of_lt_of_le hd hlt h2)
  | Or.inr heq => le_congr d (eq_symm heq) (eq_refl z) h2

theorem add_lt_add_right (d : Nat) (z : QPair) {x y : QPair} (h : lt d x y) :
    lt d (add x z) (add y z) :=
  lt_congr d (add_comm z x) (add_comm z y) (add_lt_add_left d z h)

theorem add_le_add_right (d : Nat) (z : QPair) {x y : QPair} (h : le d x y) :
    le d (add x z) (add y z) :=
  match h with
  | Or.inl hlt => Or.inl (add_lt_add_right d z hlt)
  | Or.inr heq => Or.inr (add_congr heq (eq_refl z))

theorem add_le_add_left (d : Nat) (z : QPair) {x y : QPair} (h : le d x y) :
    le d (add z x) (add z y) :=
  le_congr d (add_comm x z) (add_comm y z) (add_le_add_right d z h)

theorem pos_add_nonneg {d : Nat} (hd : NoRatSqrt d) {x y : QPair}
    (hx : Pos d x) (hy : nonneg d y) : Pos d (add x y) :=
  match hy with
  | Or.inl hyp => pos_add hd hx hyp
  | Or.inr hy0 => pos_congr d (eq_symm (eq_trans (add_congr (eq_refl x) hy0) (add_zero x))) hx

theorem nonneg_add {d : Nat} (hd : NoRatSqrt d) {x y : QPair}
    (hx : nonneg d x) (hy : nonneg d y) : nonneg d (add x y) :=
  match hx with
  | Or.inl hxp => Or.inl (pos_add_nonneg hd hxp hy)
  | Or.inr hx0 => nonneg_congr d (eq_symm (eq_trans (add_congr hx0 (eq_refl y)) (zero_add y))) hy

theorem mul_nonneg {d : Nat} (hd : NoRatSqrt d) {x y : QPair}
    (hx : nonneg d x) (hy : nonneg d y) : nonneg d (mul d x y) :=
  match hx with
  | Or.inr hx0 => Or.inr (eq_trans (mul_congr d hx0 (eq_refl y)) (zero_mul d y))
  | Or.inl hxp =>
    match hy with
    | Or.inl hyp => Or.inl (mul_pos hd hxp hyp)
    | Or.inr hy0 => Or.inr (eq_trans (mul_congr d (eq_refl x) hy0) (mul_zero d x))

theorem mul_eq_zero_iff {d : Nat} (hd : NoRatSqrt d) {x y : QPair} :
    eq (mul d x y) zero ↔ eq x zero ∨ eq y zero := by
  constructor
  · intro h
    match pos_trichotomy hd x with
    | Or.inr (Or.inl hx0) => exact Or.inl hx0
    | Or.inl hxp =>
      match pos_trichotomy hd y with
      | Or.inr (Or.inl hy0) => exact Or.inr hy0
      | Or.inl hyp => exact False.elim (pos_not_zero d _ (mul_pos hd hxp hyp) h)
      | Or.inr (Or.inr hyn) =>
        have hbad : Pos d (mul d x (neg y)) := mul_pos hd hxp hyn
        exact False.elim (pos_not_zero d _ hbad (eq_trans (mul_neg_right d x y) (neg_congr h)))
    | Or.inr (Or.inr hxn) =>
      match pos_trichotomy hd y with
      | Or.inr (Or.inl hy0) => exact Or.inr hy0
      | Or.inl hyp =>
        have hbad : Pos d (mul d (neg x) y) := mul_pos hd hxn hyp
        exact False.elim (pos_not_zero d _ hbad (eq_trans (neg_mul_left d x y) (neg_congr h)))
      | Or.inr (Or.inr hyn) =>
        have hbad : Pos d (mul d (neg x) (neg y)) := mul_pos hd hxn hyn
        exact False.elim (pos_not_zero d _ hbad (eq_trans (neg_mul_neg d x y) h))
  · intro h
    match h with
    | Or.inl hx0 => exact eq_trans (mul_congr d hx0 (eq_refl y)) (zero_mul d y)
    | Or.inr hy0 => exact eq_trans (mul_congr d (eq_refl x) hy0) (mul_zero d x)

theorem inv_pos {d : Nat} (hd : NoRatSqrt d) {x : QPair} (hx : Pos d x) : Pos d (inv d x) := by
  have hxne : ¬ eq x zero := pos_not_zero d x hx
  have hmul : eq (mul d x (inv d x)) one := mul_inv_cancel hd hxne
  match pos_trichotomy hd (inv d x) with
  | Or.inl hp => exact hp
  | Or.inr (Or.inl h0) =>
    have h10 : eq one zero := eq_trans (eq_symm hmul) (eq_trans (mul_congr d (eq_refl x) h0) (mul_zero d x))
    exact False.elim (pos_not_zero d one (pos_one d) h10)
  | Or.inr (Or.inr hn) =>
    have hneg1 : Pos d (neg one) :=
      pos_congr d (eq_trans (mul_neg_right d x (inv d x)) (neg_congr hmul)) (mul_pos hd hx hn)
    exact False.elim (pos_neg_false hd (pos_one d) hneg1)

theorem mul_lt_mul_of_pos_right {d : Nat} (hd : NoRatSqrt d) {x y z : QPair}
    (hz : Pos d z) (h : lt d x y) : lt d (mul d x z) (mul d y z) :=
  pos_congr d (sub_mul d y x z) (mul_pos hd h hz)

theorem mul_lt_mul_of_pos_left {d : Nat} (hd : NoRatSqrt d) {x y z : QPair}
    (hz : Pos d z) (h : lt d x y) : lt d (mul d z x) (mul d z y) :=
  lt_congr d (mul_comm d x z) (mul_comm d y z) (mul_lt_mul_of_pos_right hd hz h)

theorem mul_lt_mul_of_pos_right_iff {d : Nat} (hd : NoRatSqrt d) {x y z : QPair}
    (hz : Pos d z) : lt d (mul d x z) (mul d y z) ↔ lt d x y := by
  constructor
  · intro h
    match trichotomy hd x y with
    | Or.inl hlt => exact hlt
    | Or.inr (Or.inl heq) =>
      exact False.elim (lt_irrefl d (mul d y z) (lt_congr d (mul_congr d heq (eq_refl z)) (eq_refl _) h))
    | Or.inr (Or.inr hgt) =>
      exact False.elim (lt_irrefl d (mul d x z) (lt_trans hd h (mul_lt_mul_of_pos_right hd hz hgt)))
  · exact mul_lt_mul_of_pos_right hd hz

theorem mul_le_mul_of_nonneg_right {d : Nat} (hd : NoRatSqrt d) {x y z : QPair}
    (hz : nonneg d z) (h : le d x y) : le d (mul d x z) (mul d y z) :=
  match hz with
  | Or.inr hz0 =>
    Or.inr (eq_trans (mul_congr d (eq_refl x) hz0)
      (eq_trans (mul_zero d x) (eq_symm (eq_trans (mul_congr d (eq_refl y) hz0) (mul_zero d y)))))
  | Or.inl hzp =>
    match h with
    | Or.inl hlt => Or.inl (mul_lt_mul_of_pos_right hd hzp hlt)
    | Or.inr heq => Or.inr (mul_congr d heq (eq_refl z))

theorem sq_nonneg {d : Nat} (hd : NoRatSqrt d) (x : QPair) : nonneg d (mul d x x) :=
  match pos_trichotomy hd x with
  | Or.inl hp => Or.inl (mul_pos hd hp hp)
  | Or.inr (Or.inl h0) => Or.inr (eq_trans (mul_congr d h0 h0) (mul_zero d zero))
  | Or.inr (Or.inr hn) => Or.inl (pos_congr d (neg_mul_neg d x x) (mul_pos hd hn hn))

theorem sq_lt_sq_of_nonneg {d : Nat} (hd : NoRatSqrt d) {x y : QPair}
    (hx : nonneg d x) (h : lt d x y) : lt d (mul d x x) (mul d y y) := by
  have hy : Pos d y := (pos_iff_zero_lt d y).mpr (lt_of_le_of_lt hd ((nonneg_iff_zero_le d x).mp hx) h)
  have h1 : le d (mul d x x) (mul d x y) :=
    le_congr d (mul_comm d x x) (mul_comm d y x) (mul_le_mul_of_nonneg_right hd hx (le_of_lt d h))
  have h2 : lt d (mul d x y) (mul d y y) := mul_lt_mul_of_pos_right hd hy h
  exact lt_of_le_of_lt hd h1 h2

theorem sq_le_sq_of_nonneg {d : Nat} (hd : NoRatSqrt d) {x y : QPair}
    (hx : nonneg d x) (h : le d x y) : le d (mul d x x) (mul d y y) :=
  match h with
  | Or.inl hlt => Or.inl (sq_lt_sq_of_nonneg hd hx hlt)
  | Or.inr heq => Or.inr (mul_congr d heq heq)

theorem lt_of_sq_lt_sq {d : Nat} (hd : NoRatSqrt d) {x y : QPair}
    (hy : nonneg d y) (h : lt d (mul d x x) (mul d y y)) : lt d x y :=
  match trichotomy hd x y with
  | Or.inl hlt => hlt
  | Or.inr (Or.inl heq) =>
    False.elim (lt_irrefl d (mul d x x)
      (lt_congr d (eq_refl _) (mul_congr d (eq_symm heq) (eq_symm heq)) h))
  | Or.inr (Or.inr hgt) =>
    False.elim (not_le_of_lt hd h (Or.inl (sq_lt_sq_of_nonneg hd hy hgt)))

theorem le_of_sq_le {d : Nat} (hd : NoRatSqrt d) {x y : QPair}
    (hy : nonneg d y) (h : le d (mul d x x) (mul d y y)) : le d x y :=
  match trichotomy hd x y with
  | Or.inl hlt => Or.inl hlt
  | Or.inr (Or.inl heq) => Or.inr heq
  | Or.inr (Or.inr hgt) =>
    False.elim (not_le_of_lt hd (sq_lt_sq_of_nonneg hd hy hgt) h)

def half (x : QPair) : QPair := ⟨QRat.half x.a, QRat.half x.b⟩

theorem half_add_half (x : QPair) : eq (add (half x) (half x)) x :=
  ⟨QRat.half_add_half x.a, QRat.half_add_half x.b⟩

theorem half_pos (d : Nat) {x : QPair} (hx : Pos d x) : Pos d (half x) := by
  have heq : eq (mul d (emb (QRat.half QRat.one)) x) (half x) := by
    have h1 : QRat.eq (QRat.mul (QRat.half QRat.one) x.a) (QRat.half x.a) := by
      have s := QRat.mul_congr (QRat.eq_refl (QRat.ofNat 2)) (QRat.eq_refl (QRat.mul (QRat.half QRat.one) x.a))
      have t1 : QRat.eq (QRat.mul (QRat.ofNat 2) (QRat.mul (QRat.half QRat.one) x.a)) x.a :=
        QRat.eq_trans (QRat.eq_symm (QRat.mul_assoc (QRat.ofNat 2) (QRat.half QRat.one) x.a))
          (QRat.eq_trans (QRat.mul_congr (QRat.two_mul_half QRat.one) (QRat.eq_refl x.a)) (QRat.one_mul x.a))
      have t2 : QRat.eq (QRat.mul (QRat.ofNat 2) (QRat.half x.a)) x.a := QRat.two_mul_half x.a
      have t3 : QRat.eq (QRat.mul (QRat.ofNat 2) (QRat.mul (QRat.half QRat.one) x.a))
                        (QRat.mul (QRat.ofNat 2) (QRat.half x.a)) := QRat.eq_trans t1 (QRat.eq_symm t2)
      match QRat.trichotomy (QRat.mul (QRat.half QRat.one) x.a) (QRat.half x.a) with
      | Or.inr (Or.inl he) => exact he
      | Or.inl hlt =>
        have hbad := QRat.mul_lt_mul_of_pos_left ((QRat.ofNat_pos_iff 2).mpr (nat_zero_lt_succ 1)) hlt
        exact False.elim (QRat.lt_irrefl _ (QRat.lt_congr t3 (QRat.eq_refl _) hbad))
      | Or.inr (Or.inr hgt) =>
        have hbad := QRat.mul_lt_mul_of_pos_left ((QRat.ofNat_pos_iff 2).mpr (nat_zero_lt_succ 1)) hgt
        exact False.elim (QRat.lt_irrefl _ (QRat.lt_congr (QRat.eq_symm t3) (QRat.eq_refl _) hbad))
    have h2 : QRat.eq (QRat.mul (QRat.half QRat.one) x.b) (QRat.half x.b) := by
      have t1 : QRat.eq (QRat.mul (QRat.ofNat 2) (QRat.mul (QRat.half QRat.one) x.b)) x.b :=
        QRat.eq_trans (QRat.eq_symm (QRat.mul_assoc (QRat.ofNat 2) (QRat.half QRat.one) x.b))
          (QRat.eq_trans (QRat.mul_congr (QRat.two_mul_half QRat.one) (QRat.eq_refl x.b)) (QRat.one_mul x.b))
      have t2 : QRat.eq (QRat.mul (QRat.ofNat 2) (QRat.half x.b)) x.b := QRat.two_mul_half x.b
      have t3 := QRat.eq_trans t1 (QRat.eq_symm t2)
      match QRat.trichotomy (QRat.mul (QRat.half QRat.one) x.b) (QRat.half x.b) with
      | Or.inr (Or.inl he) => exact he
      | Or.inl hlt =>
        have hbad := QRat.mul_lt_mul_of_pos_left ((QRat.ofNat_pos_iff 2).mpr (nat_zero_lt_succ 1)) hlt
        exact False.elim (QRat.lt_irrefl _ (QRat.lt_congr t3 (QRat.eq_refl _) hbad))
      | Or.inr (Or.inr hgt) =>
        have hbad := QRat.mul_lt_mul_of_pos_left ((QRat.ofNat_pos_iff 2).mpr (nat_zero_lt_succ 1)) hgt
        exact False.elim (QRat.lt_irrefl _ (QRat.lt_congr (QRat.eq_symm t3) (QRat.eq_refl _) hbad))
    exact ⟨QRat.eq_trans (QRat.add_congr h1
              (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl _) (QRat.zero_mul x.b)) (QRat.mul_zero _)))
            (QRat.add_zero _),
           QRat.eq_trans (QRat.add_congr h2 (QRat.zero_mul x.a)) (QRat.add_zero _)⟩
  exact pos_congr d heq (pos_scale d (QRat.half_pos (x := QRat.one) (nat_zero_lt_succ 0)) hx)

/-- Exact zero-axiom, zero-NatOps Bool decision procedure for Pos d on QPair. -/
def posBool (d : Nat) (x : QPair) : Bool :=
  match QRat.ltBool QRat.zero x.a with
  | true =>
    match QRat.ltBool x.b QRat.zero with
    | true => QRat.ltBool (QRat.mul (QRat.ofNat d) (QRat.mul x.b x.b)) (QRat.mul x.a x.a)
    | false => true
  | false =>
    match QRat.ltBool x.a QRat.zero with
    | true =>
      match QRat.ltBool QRat.zero x.b with
      | true => QRat.ltBool (QRat.mul x.a x.a) (QRat.mul (QRat.ofNat d) (QRat.mul x.b x.b))
      | false => false
    | false => QRat.ltBool QRat.zero x.b

def ltBool (d : Nat) (x y : QPair) : Bool := posBool d (sub y x)

theorem posBool_true_iff (d : Nat) (x : QPair) : posBool d x = true ↔ Pos d x := by
  unfold posBool
  match ha_pos : QRat.ltBool QRat.zero x.a with
  | true =>
    have hpa : QRat.pos x.a := (QRat.pos_iff_zero_lt x.a).mpr ((QRat.ltBool_true_iff _ _).mp ha_pos)
    match hb_neg : QRat.ltBool x.b QRat.zero with
    | true =>
      have hblt : QRat.lt x.b QRat.zero := (QRat.ltBool_true_iff _ _).mp hb_neg
      constructor
      · intro hdom
        exact Or.inr (Or.inl ⟨hpa, hblt, (QRat.ltBool_true_iff _ _).mp hdom⟩)
      · intro hp
        match hp with
        | Or.inl ⟨_, hbn, _⟩ =>
          exact False.elim (QRat.not_le_of_lt hblt ((QRat.nonneg_iff_zero_le x.b).mp hbn))
        | Or.inr (Or.inl ⟨_, _, hdom⟩) => exact (QRat.ltBool_true_iff _ _).mpr hdom
        | Or.inr (Or.inr ⟨halt, _, _⟩) =>
          exact False.elim (QRat.lt_irrefl QRat.zero (QRat.lt_trans ((QRat.pos_iff_zero_lt x.a).mp hpa) halt))
    | false =>
      have hbn : QRat.nonneg x.b := (QRat.nonneg_iff_zero_le x.b).mpr ((QRat.ltBool_false_iff _ _).mp hb_neg)
      exact ⟨fun _ => Or.inl ⟨natLe_of_lt hpa, hbn, Or.inl hpa⟩, fun _ => rfl⟩
  | false =>
    have ha_le : QRat.le x.a QRat.zero := (QRat.ltBool_false_iff _ _).mp ha_pos
    match ha_neg : QRat.ltBool x.a QRat.zero with
    | true =>
      have halt : QRat.lt x.a QRat.zero := (QRat.ltBool_true_iff _ _).mp ha_neg
      match hb_pos : QRat.ltBool QRat.zero x.b with
      | true =>
        have hpb : QRat.pos x.b := (QRat.pos_iff_zero_lt x.b).mpr ((QRat.ltBool_true_iff _ _).mp hb_pos)
        constructor
        · intro hdom
          exact Or.inr (Or.inr ⟨halt, hpb, (QRat.ltBool_true_iff _ _).mp hdom⟩)
        · intro hp
          match hp with
          | Or.inl ⟨han, _, _⟩ =>
            exact False.elim (QRat.not_le_of_lt halt ((QRat.nonneg_iff_zero_le x.a).mp han))
          | Or.inr (Or.inl ⟨hpa, _, _⟩) =>
            exact False.elim (QRat.lt_irrefl QRat.zero (QRat.lt_trans ((QRat.pos_iff_zero_lt x.a).mp hpa) halt))
          | Or.inr (Or.inr ⟨_, _, hdom⟩) => exact (QRat.ltBool_true_iff _ _).mpr hdom
      | false =>
        have hb_le : QRat.le x.b QRat.zero := (QRat.ltBool_false_iff _ _).mp hb_pos
        constructor
        · intro hf; exact Bool.noConfusion hf
        · intro hp
          match hp with
          | Or.inl ⟨han, _, _⟩ =>
            exact False.elim (QRat.not_le_of_lt halt ((QRat.nonneg_iff_zero_le x.a).mp han))
          | Or.inr (Or.inl ⟨hpa, _, _⟩) =>
            exact False.elim (QRat.lt_irrefl QRat.zero (QRat.lt_trans ((QRat.pos_iff_zero_lt x.a).mp hpa) halt))
          | Or.inr (Or.inr ⟨_, hpb, _⟩) =>
            exact False.elim (QRat.not_le_of_lt ((QRat.pos_iff_zero_lt x.b).mp hpb) hb_le)
    | false =>
      have ha_ge : QRat.le QRat.zero x.a := (QRat.ltBool_false_iff _ _).mp ha_neg
      have ha_nn : QRat.nonneg x.a := (QRat.nonneg_iff_zero_le x.a).mpr ha_ge
      constructor
      · intro hb
        have hpb : QRat.pos x.b := (QRat.pos_iff_zero_lt x.b).mpr ((QRat.ltBool_true_iff _ _).mp hb)
        exact Or.inl ⟨ha_nn, natLe_of_lt hpb, Or.inr hpb⟩
      · intro hp
        match hp with
        | Or.inl ⟨_, _, Or.inl hpa⟩ =>
          exact False.elim (QRat.not_le_of_lt ((QRat.pos_iff_zero_lt x.a).mp hpa) ha_le)
        | Or.inl ⟨_, _, Or.inr hpb⟩ =>
          exact (QRat.ltBool_true_iff _ _).mpr ((QRat.pos_iff_zero_lt x.b).mp hpb)
        | Or.inr (Or.inl ⟨hpa, _, _⟩) =>
          exact False.elim (QRat.not_le_of_lt ((QRat.pos_iff_zero_lt x.a).mp hpa) ha_le)
        | Or.inr (Or.inr ⟨halt, _, _⟩) =>
          exact False.elim (QRat.not_le_of_lt halt ha_ge)

theorem ltBool_true_iff (d : Nat) (x y : QPair) : ltBool d x y = true ↔ lt d x y :=
  posBool_true_iff d (sub y x)

theorem ltBool_false_iff {d : Nat} (hd : NoRatSqrt d) (x y : QPair) :
    ltBool d x y = false ↔ le d y x := by
  constructor
  · intro h
    match trichotomy hd x y with
    | Or.inl hlt =>
      have ht := (ltBool_true_iff d x y).mpr hlt
      rw [h] at ht
      exact Bool.noConfusion ht
    | Or.inr (Or.inl heq) => exact Or.inr (eq_symm heq)
    | Or.inr (Or.inr hgt) => exact Or.inl hgt
  · intro hle
    match h : ltBool d x y with
    | false => rfl
    | true =>
      exact False.elim (not_le_of_lt hd ((ltBool_true_iff d x y).mp h) hle)

theorem archimedean {d : Nat} (hd : NoRatSqrt d) (target delta : QPair) (hdelta : Pos d delta) :
    ∃ n : Nat, lt d target (mul d delta (emb (QRat.ofNat (pow2 n)))) := by
  let ⟨q_lo, hq_lo_pos_k, hq_lo_lt⟩ := qp_dense hd zero delta ((pos_iff_zero_lt d delta).mp hdelta)
  have hq_lo_pos : QRat.pos q_lo := (pos_emb_iff d q_lo).mp ((pos_iff_zero_lt d (emb q_lo)).mpr hq_lo_pos_k)
  have h_t_lt : lt d target (add target one) := by
    have heq : eq (sub (add target one) target) one :=
      eq_trans (add_congr (add_comm target one) (eq_refl (neg target))) (add_sub_cancel one target)
    exact pos_congr d (eq_symm heq) (pos_one d)
  let ⟨q_hi, h_t_lt_hi, _⟩ := qp_dense hd target (add target one) h_t_lt
  let ⟨n, hn⟩ := QRat.archimedean q_hi q_lo hq_lo_pos
  refine ⟨n, ?_⟩
  have h1 : lt d (emb q_hi) (mul d (emb q_lo) (emb (QRat.ofNat (pow2 n)))) :=
    lt_congr d (eq_refl _) (emb_mul d q_lo (QRat.ofNat (pow2 n))) ((emb_lt d _ _).mp hn)
  have h2 : lt d (mul d (emb q_lo) (emb (QRat.ofNat (pow2 n))))
                 (mul d delta (emb (QRat.ofNat (pow2 n)))) :=
    mul_lt_mul_of_pos_right hd ((pos_emb_iff d _).mpr ((QRat.ofNat_pos_iff _).mpr (pow2_pos n))) hq_lo_lt
  exact lt_trans hd h_t_lt_hi (lt_trans hd h1 h2)

end QPair

/-! ## Section 2: Independence of (d1, d2) and NoQPairSqrt lift -/

set_option genInjectivity false in
structure IndepPair (d1 d2 : Nat) : Prop where
  hd1 : NoRatSqrt d1
  hd2 : NoRatSqrt d2
  hd12 : NoRatSqrt (d1 * d2)

theorem noQPairSqrt_of_indep {d1 d2 : Nat} (hi : IndepPair d1 d2) (x : QPair) :
    ¬ QPair.eq (QPair.mul d1 x x) (QPair.emb (QRat.ofNat d2)) := by
  intro heq
  have hre : QRat.eq (QRat.add (QRat.mul x.a x.a) (QRat.mul (QRat.ofNat d1) (QRat.mul x.b x.b)))
                     (QRat.ofNat d2) := heq.1
  have him : QRat.eq (QRat.add (QRat.mul x.a x.b) (QRat.mul x.b x.a)) QRat.zero := heq.2
  have h2ab : QRat.eq (QRat.mul (QRat.ofNat 2) (QRat.mul x.a x.b)) QRat.zero :=
    QRat.eq_trans (qrat_two_mul (QRat.mul x.a x.b))
      (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (QRat.mul_comm x.a x.b)) him)
  have hab0 : QRat.eq (QRat.mul x.a x.b) QRat.zero :=
    match QRat.mul_eq_zero_iff.mp h2ab with
    | Or.inl h20 =>
      have h2pos : QRat.pos (QRat.ofNat 2) := (QRat.ofNat_pos_iff 2).mpr (nat_zero_lt_succ 1)
      False.elim (natLt_irrefl 0 (QRat.pos_congr h20 h2pos))
    | Or.inr hab => hab
  match QRat.mul_eq_zero_iff.mp hab0 with
  | Or.inr hb0 =>
    have ha2 : QRat.eq (QRat.mul x.a x.a) (QRat.ofNat d2) :=
      QRat.eq_trans (QRat.eq_symm (QRat.add_zero _))
        (QRat.eq_trans
          (QRat.add_congr (QRat.eq_refl _)
            (QRat.eq_symm (QRat.eq_trans
              (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_congr hb0 hb0))
              (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_zero QRat.zero))
                (QRat.mul_zero _)))))
          hre)
    exact noRatSqrt_qrat hi.hd2 x.a ha2
  | Or.inl ha0 =>
    have hd1b2 : QRat.eq (QRat.mul (QRat.ofNat d1) (QRat.mul x.b x.b)) (QRat.ofNat d2) :=
      QRat.eq_trans (QRat.eq_symm (QRat.zero_add _))
        (QRat.eq_trans
          (QRat.add_congr (QRat.eq_symm (QRat.eq_trans (QRat.mul_congr ha0 ha0) (QRat.mul_zero QRat.zero)))
            (QRat.eq_refl _))
          hre)
    let r := QRat.mul (QRat.ofNat d1) x.b
    have hr2 : QRat.eq (QRat.mul r r) (QRat.ofNat (d1 * d2)) := by
      have s1 := qrat_mul_mul_mul_comm (QRat.ofNat d1) x.b (QRat.ofNat d1) x.b
      have s2 := QRat.mul_assoc (QRat.ofNat d1) (QRat.ofNat d1) (QRat.mul x.b x.b)
      have s3 := QRat.mul_congr (QRat.eq_refl (QRat.ofNat d1)) hd1b2
      exact QRat.eq_trans s1 (QRat.eq_trans s2 (QRat.eq_trans s3 (QRat.eq_symm (QRat.ofNat_mul d1 d2))))
    exact noRatSqrt_qrat hi.hd12 r hr2

/-! ## Section 3: 4-component biquadratic field QQuad = Q(sqrt(d1), sqrt(d2)) -/

set_option genInjectivity false in
structure QQuad where
  u : QPair
  v : QPair

namespace QQuad

def zero : QQuad := ⟨QPair.zero, QPair.zero⟩
def one : QQuad := ⟨QPair.one, QPair.zero⟩
def emb1 (u : QPair) : QQuad := ⟨u, QPair.zero⟩
def emb2 (w : QPair) : QQuad := ⟨QPair.emb w.a, QPair.emb w.b⟩
def embQ (q : QRat) : QQuad := ⟨QPair.emb q, QPair.zero⟩
def s1 : QQuad := ⟨QPair.s, QPair.zero⟩
def s2 : QQuad := ⟨QPair.zero, QPair.one⟩
def s12 : QQuad := ⟨QPair.zero, QPair.s⟩

def add (x y : QQuad) : QQuad := ⟨QPair.add x.u y.u, QPair.add x.v y.v⟩
def neg (x : QQuad) : QQuad := ⟨QPair.neg x.u, QPair.neg x.v⟩
def sub (x y : QQuad) : QQuad := add x (neg y)

def mul (d1 d2 : Nat) (x y : QQuad) : QQuad :=
  let D2 := QPair.emb (QRat.ofNat d2)
  ⟨QPair.add (QPair.mul d1 x.u y.u) (QPair.mul d1 D2 (QPair.mul d1 x.v y.v)),
   QPair.add (QPair.mul d1 x.u y.v) (QPair.mul d1 x.v y.u)⟩

def conj2 (x : QQuad) : QQuad := ⟨x.u, QPair.neg x.v⟩

def norm2 (d1 d2 : Nat) (x : QQuad) : QPair :=
  QPair.sub (QPair.mul d1 x.u x.u)
    (QPair.mul d1 (QPair.emb (QRat.ofNat d2)) (QPair.mul d1 x.v x.v))

def inv (d1 d2 : Nat) (x : QQuad) : QQuad :=
  let ninv := QPair.inv d1 (norm2 d1 d2 x)
  ⟨QPair.mul d1 x.u ninv, QPair.mul d1 (QPair.neg x.v) ninv⟩

def eq (x y : QQuad) : Prop := QPair.eq x.u y.u ∧ QPair.eq x.v y.v

theorem eq_refl (x : QQuad) : eq x x := ⟨QPair.eq_refl x.u, QPair.eq_refl x.v⟩

theorem eq_symm {x y : QQuad} (h : eq x y) : eq y x := ⟨QPair.eq_symm h.1, QPair.eq_symm h.2⟩

theorem eq_trans {x y z : QQuad} (h1 : eq x y) (h2 : eq y z) : eq x z :=
  ⟨QPair.eq_trans h1.1 h2.1, QPair.eq_trans h1.2 h2.2⟩

theorem add_congr {x1 x2 y1 y2 : QQuad} (hx : eq x1 x2) (hy : eq y1 y2) :
    eq (add x1 y1) (add x2 y2) :=
  ⟨QPair.add_congr hx.1 hy.1, QPair.add_congr hx.2 hy.2⟩

theorem neg_congr {x y : QQuad} (h : eq x y) : eq (neg x) (neg y) :=
  ⟨QPair.neg_congr h.1, QPair.neg_congr h.2⟩

theorem sub_congr {x1 x2 y1 y2 : QQuad} (hx : eq x1 x2) (hy : eq y1 y2) :
    eq (sub x1 y1) (sub x2 y2) :=
  add_congr hx (neg_congr hy)

theorem mul_congr (d1 d2 : Nat) {x1 x2 y1 y2 : QQuad} (hx : eq x1 x2) (hy : eq y1 y2) :
    eq (mul d1 d2 x1 y1) (mul d1 d2 x2 y2) :=
  ⟨QPair.add_congr (QPair.mul_congr d1 hx.1 hy.1)
      (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.mul_congr d1 hx.2 hy.2)),
   QPair.add_congr (QPair.mul_congr d1 hx.1 hy.2) (QPair.mul_congr d1 hx.2 hy.1)⟩

theorem norm2_congr (d1 d2 : Nat) {x y : QQuad} (h : eq x y) :
    QPair.eq (norm2 d1 d2 x) (norm2 d1 d2 y) :=
  QPair.sub_congr (QPair.mul_congr d1 h.1 h.1)
    (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.mul_congr d1 h.2 h.2))

theorem add_comm (x y : QQuad) : eq (add x y) (add y x) :=
  ⟨QPair.add_comm x.u y.u, QPair.add_comm x.v y.v⟩

theorem add_assoc (x y z : QQuad) : eq (add (add x y) z) (add x (add y z)) :=
  ⟨QPair.add_assoc x.u y.u z.u, QPair.add_assoc x.v y.v z.v⟩

theorem add_zero (x : QQuad) : eq (add x zero) x :=
  ⟨QPair.add_zero x.u, QPair.add_zero x.v⟩

theorem zero_add (x : QQuad) : eq (add zero x) x :=
  ⟨QPair.zero_add x.u, QPair.zero_add x.v⟩

theorem add_neg_self (x : QQuad) : eq (add x (neg x)) zero :=
  ⟨QPair.add_neg_self x.u, QPair.add_neg_self x.v⟩

theorem neg_add_self (x : QQuad) : eq (add (neg x) x) zero :=
  ⟨QPair.neg_add_self x.u, QPair.neg_add_self x.v⟩

theorem sub_self (x : QQuad) : eq (sub x x) zero := add_neg_self x

theorem neg_neg (x : QQuad) : neg (neg x) = x := rfl

theorem neg_add (x y : QQuad) : eq (neg (add x y)) (add (neg x) (neg y)) :=
  ⟨QPair.neg_add x.u y.u, QPair.neg_add x.v y.v⟩

theorem mul_comm (d1 d2 : Nat) (x y : QQuad) : eq (mul d1 d2 x y) (mul d1 d2 y x) :=
  ⟨QPair.add_congr (QPair.mul_comm d1 x.u y.u)
      (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.mul_comm d1 x.v y.v)),
   QPair.eq_trans (QPair.add_comm _ _)
      (QPair.add_congr (QPair.mul_comm d1 x.v y.u) (QPair.mul_comm d1 x.u y.v))⟩

theorem mul_one (d1 d2 : Nat) (x : QQuad) : eq (mul d1 d2 x one) x :=
  ⟨QPair.eq_trans
      (QPair.add_congr (QPair.mul_one d1 x.u)
        (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.mul_zero d1 x.v))
          (QPair.mul_zero d1 _)))
      (QPair.add_zero x.u),
   QPair.eq_trans (QPair.add_congr (QPair.mul_zero d1 x.u) (QPair.mul_one d1 x.v))
      (QPair.zero_add x.v)⟩

theorem one_mul (d1 d2 : Nat) (x : QQuad) : eq (mul d1 d2 one x) x :=
  eq_trans (mul_comm d1 d2 one x) (mul_one d1 d2 x)

theorem mul_zero (d1 d2 : Nat) (x : QQuad) : eq (mul d1 d2 x zero) zero :=
  ⟨QPair.eq_trans
      (QPair.add_congr (QPair.mul_zero d1 x.u)
        (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.mul_zero d1 x.v))
          (QPair.mul_zero d1 _)))
      (QPair.add_zero QPair.zero),
   QPair.eq_trans (QPair.add_congr (QPair.mul_zero d1 x.u) (QPair.mul_zero d1 x.v))
      (QPair.add_zero QPair.zero)⟩

theorem zero_mul (d1 d2 : Nat) (x : QQuad) : eq (mul d1 d2 zero x) zero :=
  eq_trans (mul_comm d1 d2 zero x) (mul_zero d1 d2 x)

theorem mul_add (d1 d2 : Nat) (x y z : QQuad) :
    eq (mul d1 d2 x (add y z)) (add (mul d1 d2 x y) (mul d1 d2 x z)) := by
  let D2 := QPair.emb (QRat.ofNat d2)
  constructor
  · have t1 := QPair.mul_add d1 x.u y.u z.u
    have t2 := QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.mul_add d1 x.v y.v z.v))
      (QPair.mul_add d1 D2 (QPair.mul d1 x.v y.v) (QPair.mul d1 x.v z.v))
    exact QPair.eq_trans (QPair.add_congr t1 t2) (QPair.add_add_add_comm _ _ _ _)
  · exact QPair.eq_trans (QPair.add_congr (QPair.mul_add d1 x.u y.v z.v) (QPair.mul_add d1 x.v y.u z.u))
      (QPair.add_add_add_comm _ _ _ _)

theorem add_mul (d1 d2 : Nat) (x y z : QQuad) :
    eq (mul d1 d2 (add x y) z) (add (mul d1 d2 x z) (mul d1 d2 y z)) :=
  eq_trans (mul_comm d1 d2 (add x y) z)
    (eq_trans (mul_add d1 d2 z x y) (add_congr (mul_comm d1 d2 z x) (mul_comm d1 d2 z y)))

theorem mul_assoc (d1 d2 : Nat) (x y z : QQuad) :
    eq (mul d1 d2 (mul d1 d2 x y) z) (mul d1 d2 x (mul d1 d2 y z)) := by
  let D2 := QPair.emb (QRat.ofNat d2)
  constructor
  · have eL := QPair.add_congr
      (QPair.eq_trans (QPair.add_mul d1 _ _ z.u)
        (QPair.add_congr (QPair.mul_assoc d1 x.u y.u z.u)
          (QPair.eq_trans (QPair.mul_assoc d1 D2 (QPair.mul d1 x.v y.v) z.u)
            (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.mul_assoc d1 x.v y.v z.u)))))
      (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.add_mul d1 _ _ z.v))
        (QPair.eq_trans (QPair.mul_add d1 D2 _ _)
          (QPair.add_congr
            (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.mul_assoc d1 x.u y.v z.v))
              (QPair.mul_left_comm d1 D2 x.u (QPair.mul d1 y.v z.v)))
            (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.mul_assoc d1 x.v y.u z.v)))))
    have eR := QPair.add_congr
      (QPair.mul_add d1 x.u (QPair.mul d1 y.u z.u) (QPair.mul d1 D2 (QPair.mul d1 y.v z.v)))
      (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.mul_add d1 x.v _ _))
        (QPair.mul_add d1 D2 (QPair.mul d1 x.v (QPair.mul d1 y.u z.v))
          (QPair.mul d1 x.v (QPair.mul d1 y.v z.u))))
    exact QPair.eq_trans eL
      (QPair.eq_trans (QPair.add_add_add_comm _ _ _ _)
        (QPair.eq_trans (QPair.add_congr (QPair.eq_refl _) (QPair.add_comm _ _))
          (QPair.eq_symm eR)))
  · have eL := QPair.add_congr
      (QPair.eq_trans (QPair.add_mul d1 _ _ z.v)
        (QPair.add_congr (QPair.mul_assoc d1 x.u y.u z.v)
          (QPair.eq_trans (QPair.mul_assoc d1 D2 (QPair.mul d1 x.v y.v) z.v)
            (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.mul_assoc d1 x.v y.v z.v))
              (QPair.mul_left_comm d1 D2 x.v (QPair.mul d1 y.v z.v))))))
      (QPair.eq_trans (QPair.add_mul d1 _ _ z.u)
        (QPair.add_congr (QPair.mul_assoc d1 x.u y.v z.u) (QPair.mul_assoc d1 x.v y.u z.u)))
    have eR := QPair.add_congr
      (QPair.mul_add d1 x.u (QPair.mul d1 y.u z.v) (QPair.mul d1 y.v z.u))
      (QPair.mul_add d1 x.v (QPair.mul d1 y.u z.u) (QPair.mul d1 D2 (QPair.mul d1 y.v z.v)))
    exact QPair.eq_trans eL
      (QPair.eq_trans (QPair.add_add_add_comm _ _ _ _)
        (QPair.eq_trans (QPair.add_congr (QPair.eq_refl _) (QPair.add_comm _ _))
          (QPair.eq_symm eR)))

theorem mul_neg_right (d1 d2 : Nat) (x y : QQuad) :
    eq (mul d1 d2 x (neg y)) (neg (mul d1 d2 x y)) := by
  let D2 := QPair.emb (QRat.ofNat d2)
  constructor
  · exact QPair.eq_trans
      (QPair.add_congr (QPair.mul_neg_right d1 x.u y.u)
        (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.mul_neg_right d1 x.v y.v))
          (QPair.mul_neg_right d1 D2 (QPair.mul d1 x.v y.v))))
      (QPair.eq_symm (QPair.neg_add (QPair.mul d1 x.u y.u) (QPair.mul d1 D2 (QPair.mul d1 x.v y.v))))
  · exact QPair.eq_trans (QPair.add_congr (QPair.mul_neg_right d1 x.u y.v) (QPair.mul_neg_right d1 x.v y.u))
      (QPair.eq_symm (QPair.neg_add (QPair.mul d1 x.u y.v) (QPair.mul d1 x.v y.u)))

theorem s1_mul_s1 (d1 d2 : Nat) : eq (mul d1 d2 s1 s1) (embQ (QRat.ofNat d1)) :=
  ⟨QPair.eq_trans
      (QPair.add_congr (QPair.s_mul_s d1)
        (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.mul_zero d1 QPair.zero))
          (QPair.mul_zero d1 _)))
      (QPair.add_zero _),
   QPair.eq_trans (QPair.add_congr (QPair.mul_zero d1 QPair.s) (QPair.zero_mul d1 QPair.s))
      (QPair.add_zero QPair.zero)⟩

theorem s2_mul_s2 (d1 d2 : Nat) : eq (mul d1 d2 s2 s2) (embQ (QRat.ofNat d2)) :=
  ⟨QPair.eq_trans
      (QPair.add_congr (QPair.mul_zero d1 QPair.zero)
        (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.mul_one d1 QPair.one))
          (QPair.mul_one d1 _)))
      (QPair.zero_add _),
   QPair.eq_trans (QPair.add_congr (QPair.zero_mul d1 QPair.one) (QPair.mul_zero d1 QPair.one))
      (QPair.add_zero QPair.zero)⟩

theorem s1_mul_s2 (d1 d2 : Nat) : eq (mul d1 d2 s1 s2) s12 :=
  ⟨QPair.eq_trans
      (QPair.add_congr (QPair.mul_zero d1 QPair.s)
        (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.zero_mul d1 QPair.one))
          (QPair.mul_zero d1 _)))
      (QPair.add_zero QPair.zero),
   QPair.eq_trans (QPair.add_congr (QPair.mul_one d1 QPair.s) (QPair.zero_mul d1 QPair.zero))
      (QPair.add_zero QPair.s)⟩

theorem s12_mul_s12 (d1 d2 : Nat) : eq (mul d1 d2 s12 s12) (embQ (QRat.ofNat (d1 * d2))) := by
  have hcomm : QPair.eq (QPair.emb (QRat.mul (QRat.ofNat d2) (QRat.ofNat d1)))
                        (QPair.emb (QRat.ofNat (d1 * d2))) :=
    ⟨QRat.eq_trans (QRat.mul_comm (QRat.ofNat d2) (QRat.ofNat d1))
       (QRat.eq_symm (QRat.ofNat_mul d1 d2)), QRat.eq_refl QRat.zero⟩
  exact ⟨QPair.eq_trans
      (QPair.add_congr (QPair.mul_zero d1 QPair.zero)
        (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.s_mul_s d1))
          (QPair.eq_trans (QPair.eq_symm (QPair.emb_mul d1 (QRat.ofNat d2) (QRat.ofNat d1))) hcomm)))
      (QPair.zero_add _),
   QPair.eq_trans (QPair.add_congr (QPair.zero_mul d1 QPair.s) (QPair.mul_zero d1 QPair.s))
      (QPair.add_zero QPair.zero)⟩

theorem emb1_add (u1 u2 : QPair) : eq (emb1 (QPair.add u1 u2)) (add (emb1 u1) (emb1 u2)) :=
  ⟨QPair.eq_refl _, QPair.eq_symm (QPair.add_zero QPair.zero)⟩

theorem emb1_mul (d1 d2 : Nat) (u1 u2 : QPair) :
    eq (emb1 (QPair.mul d1 u1 u2)) (mul d1 d2 (emb1 u1) (emb1 u2)) :=
  ⟨QPair.eq_symm (QPair.eq_trans
      (QPair.add_congr (QPair.eq_refl _)
        (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.mul_zero d1 QPair.zero))
          (QPair.mul_zero d1 _)))
      (QPair.add_zero _)),
   QPair.eq_symm (QPair.eq_trans (QPair.add_congr (QPair.mul_zero d1 u1) (QPair.zero_mul d1 u2))
      (QPair.add_zero QPair.zero))⟩

theorem emb2_add (w1 w2 : QPair) : eq (emb2 (QPair.add w1 w2)) (add (emb2 w1) (emb2 w2)) :=
  ⟨QPair.emb_add w1.a w2.a, QPair.emb_add w1.b w2.b⟩

theorem emb2_mul (d1 d2 : Nat) (w1 w2 : QPair) :
    eq (emb2 (QPair.mul d2 w1 w2)) (mul d1 d2 (emb2 w1) (emb2 w2)) := by
  constructor
  · have h1 := QPair.emb_add (QRat.mul w1.a w2.a) (QRat.mul (QRat.ofNat d2) (QRat.mul w1.b w2.b))
    have h2 := QPair.emb_mul d1 w1.a w2.a
    have h3 := QPair.eq_trans (QPair.emb_mul d1 (QRat.ofNat d2) (QRat.mul w1.b w2.b))
      (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.emb_mul d1 w1.b w2.b))
    exact QPair.eq_trans h1 (QPair.add_congr h2 h3)
  · exact QPair.eq_trans (QPair.emb_add (QRat.mul w1.a w2.b) (QRat.mul w1.b w2.a))
      (QPair.add_congr (QPair.emb_mul d1 w1.a w2.b) (QPair.emb_mul d1 w1.b w2.a))

theorem norm2_eq_zero_iff {d1 d2 : Nat} (hi : IndepPair d1 d2) (x : QQuad) :
    QPair.eq (norm2 d1 d2 x) QPair.zero ↔ eq x zero := by
  let D2 := QPair.emb (QRat.ofNat d2)
  constructor
  · intro hn
    have hsq : QPair.eq (QPair.mul d1 x.u x.u) (QPair.mul d1 D2 (QPair.mul d1 x.v x.v)) :=
      QPair.eq_trans (QPair.eq_symm (QPair.sub_add_cancel (QPair.mul d1 x.u x.u) (QPair.mul d1 D2 (QPair.mul d1 x.v x.v))))
        (QPair.eq_trans (QPair.add_congr hn (QPair.eq_refl _)) (QPair.zero_add _))
    match QPair.pos_trichotomy hi.hd1 x.v with
    | Or.inr (Or.inl hv0) =>
      have hu2 : QPair.eq (QPair.mul d1 x.u x.u) QPair.zero :=
        QPair.eq_trans hsq
          (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.mul_congr d1 hv0 hv0))
            (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.mul_zero d1 QPair.zero))
              (QPair.mul_zero d1 D2)))
      have hu0 : QPair.eq x.u QPair.zero :=
        match (QPair.mul_eq_zero_iff hi.hd1).mp hu2 with
        | Or.inl h => h
        | Or.inr h => h
      exact ⟨hu0, hv0⟩
    | Or.inl hvp =>
      have hvne : ¬ QPair.eq x.v QPair.zero := QPair.pos_not_zero d1 x.v hvp
      let r := QPair.mul d1 x.u (QPair.inv d1 x.v)
      have hr2 : QPair.eq (QPair.mul d1 r r) D2 := by
        have s1 := QPair.mul_mul_mul_comm d1 x.u (QPair.inv d1 x.v) x.u (QPair.inv d1 x.v)
        have s2 := QPair.mul_congr d1 hsq (QPair.eq_refl (QPair.mul d1 (QPair.inv d1 x.v) (QPair.inv d1 x.v)))
        have s3 := QPair.eq_trans (QPair.mul_assoc d1 D2 (QPair.mul d1 x.v x.v) (QPair.mul d1 (QPair.inv d1 x.v) (QPair.inv d1 x.v)))
          (QPair.mul_congr d1 (QPair.eq_refl D2)
            (QPair.eq_trans (QPair.mul_mul_mul_comm d1 x.v x.v (QPair.inv d1 x.v) (QPair.inv d1 x.v))
              (QPair.eq_trans (QPair.mul_congr d1 (QPair.mul_inv_cancel hi.hd1 hvne) (QPair.mul_inv_cancel hi.hd1 hvne))
                (QPair.mul_one d1 QPair.one))))
        exact QPair.eq_trans s1 (QPair.eq_trans s2 (QPair.eq_trans s3 (QPair.mul_one d1 D2)))
      exact False.elim (noQPairSqrt_of_indep hi r hr2)
    | Or.inr (Or.inr hvn) =>
      have hvne : ¬ QPair.eq x.v QPair.zero := fun h0 =>
        QPair.pos_not_zero d1 (QPair.neg x.v) hvn (QPair.neg_congr h0)
      let r := QPair.mul d1 x.u (QPair.inv d1 x.v)
      have hr2 : QPair.eq (QPair.mul d1 r r) D2 := by
        have s1 := QPair.mul_mul_mul_comm d1 x.u (QPair.inv d1 x.v) x.u (QPair.inv d1 x.v)
        have s2 := QPair.mul_congr d1 hsq (QPair.eq_refl (QPair.mul d1 (QPair.inv d1 x.v) (QPair.inv d1 x.v)))
        have s3 := QPair.eq_trans (QPair.mul_assoc d1 D2 (QPair.mul d1 x.v x.v) (QPair.mul d1 (QPair.inv d1 x.v) (QPair.inv d1 x.v)))
          (QPair.mul_congr d1 (QPair.eq_refl D2)
            (QPair.eq_trans (QPair.mul_mul_mul_comm d1 x.v x.v (QPair.inv d1 x.v) (QPair.inv d1 x.v))
              (QPair.eq_trans (QPair.mul_congr d1 (QPair.mul_inv_cancel hi.hd1 hvne) (QPair.mul_inv_cancel hi.hd1 hvne))
                (QPair.mul_one d1 QPair.one))))
        exact QPair.eq_trans s1 (QPair.eq_trans s2 (QPair.eq_trans s3 (QPair.mul_one d1 D2)))
      exact False.elim (noQPairSqrt_of_indep hi r hr2)
  · intro hx
    have h0 := norm2_congr d1 d2 hx
    have hz : QPair.eq (norm2 d1 d2 zero) QPair.zero :=
      QPair.eq_trans (QPair.sub_congr (QPair.mul_zero d1 QPair.zero)
        (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.mul_zero d1 QPair.zero))
          (QPair.mul_zero d1 D2)))
        (QPair.sub_self QPair.zero)
    exact QPair.eq_trans h0 hz

theorem mul_inv_cancel {d1 d2 : Nat} (hi : IndepPair d1 d2) {x : QQuad} (hx : ¬ eq x zero) :
    eq (mul d1 d2 x (inv d1 d2 x)) one := by
  let D2 := QPair.emb (QRat.ofNat d2)
  have hn : ¬ QPair.eq (norm2 d1 d2 x) QPair.zero := fun h0 => hx ((norm2_eq_zero_iff hi x).mp h0)
  let ninv := QPair.inv d1 (norm2 d1 d2 x)
  constructor
  · have t1 : QPair.eq (QPair.mul d1 x.u (QPair.mul d1 x.u ninv)) (QPair.mul d1 (QPair.mul d1 x.u x.u) ninv) :=
      QPair.eq_symm (QPair.mul_assoc d1 x.u x.u ninv)
    have t2 : QPair.eq (QPair.mul d1 D2 (QPair.mul d1 x.v (QPair.mul d1 (QPair.neg x.v) ninv)))
                       (QPair.mul d1 (QPair.neg (QPair.mul d1 D2 (QPair.mul d1 x.v x.v))) ninv) := by
      have s1 := QPair.mul_congr d1 (QPair.eq_refl D2)
        (QPair.eq_trans (QPair.eq_symm (QPair.mul_assoc d1 x.v (QPair.neg x.v) ninv))
          (QPair.mul_congr d1 (QPair.mul_neg_right d1 x.v x.v) (QPair.eq_refl ninv)))
      have s2 := QPair.eq_trans (QPair.eq_symm (QPair.mul_assoc d1 D2 (QPair.neg (QPair.mul d1 x.v x.v)) ninv))
        (QPair.mul_congr d1 (QPair.mul_neg_right d1 D2 (QPair.mul d1 x.v x.v)) (QPair.eq_refl ninv))
      exact QPair.eq_trans s1 s2
    exact QPair.eq_trans (QPair.add_congr t1 t2)
      (QPair.eq_trans (QPair.eq_symm (QPair.add_mul d1 _ _ ninv)) (QPair.mul_inv_cancel hi.hd1 hn))
  · have t1 : QPair.eq (QPair.mul d1 x.u (QPair.mul d1 (QPair.neg x.v) ninv))
                       (QPair.neg (QPair.mul d1 (QPair.mul d1 x.u x.v) ninv)) :=
      QPair.eq_trans (QPair.eq_symm (QPair.mul_assoc d1 x.u (QPair.neg x.v) ninv))
        (QPair.eq_trans (QPair.mul_congr d1 (QPair.mul_neg_right d1 x.u x.v) (QPair.eq_refl ninv))
          (QPair.neg_mul_left d1 (QPair.mul d1 x.u x.v) ninv))
    have t2 : QPair.eq (QPair.mul d1 x.v (QPair.mul d1 x.u ninv))
                       (QPair.mul d1 (QPair.mul d1 x.u x.v) ninv) :=
      QPair.eq_trans (QPair.eq_symm (QPair.mul_assoc d1 x.v x.u ninv))
        (QPair.mul_congr d1 (QPair.mul_comm d1 x.v x.u) (QPair.eq_refl ninv))
    exact QPair.eq_trans (QPair.add_congr t1 t2) (QPair.neg_add_self _)

/-! ## Section 4: Total order on QQuad via polynomial norm dominance in Q(sqrt(d1)) -/

def Pos (d1 d2 : Nat) (x : QQuad) : Prop :=
  let D2 := QPair.emb (QRat.ofNat d2)
  (QPair.nonneg d1 x.u ∧ QPair.nonneg d1 x.v ∧ (QPair.Pos d1 x.u ∨ QPair.Pos d1 x.v))
  ∨ (QPair.Pos d1 x.u ∧ QPair.lt d1 x.v QPair.zero ∧
      QPair.lt d1 (QPair.mul d1 D2 (QPair.mul d1 x.v x.v)) (QPair.mul d1 x.u x.u))
  ∨ (QPair.lt d1 x.u QPair.zero ∧ QPair.Pos d1 x.v ∧
      QPair.lt d1 (QPair.mul d1 x.u x.u) (QPair.mul d1 D2 (QPair.mul d1 x.v x.v)))

def lt (d1 d2 : Nat) (x y : QQuad) : Prop := Pos d1 d2 (sub y x)
def le (d1 d2 : Nat) (x y : QQuad) : Prop := lt d1 d2 x y ∨ eq x y

theorem pos_congr (d1 d2 : Nat) {x y : QQuad} (h : eq x y) (hx : Pos d1 d2 x) : Pos d1 d2 y := by
  let D2 := QPair.emb (QRat.ofNat d2)
  match hx with
  | Or.inl ⟨hu, hv, huv⟩ =>
    exact Or.inl ⟨QPair.nonneg_congr d1 h.1 hu, QPair.nonneg_congr d1 h.2 hv,
      match huv with
      | Or.inl hpu => Or.inl (QPair.pos_congr d1 h.1 hpu)
      | Or.inr hpv => Or.inr (QPair.pos_congr d1 h.2 hpv)⟩
  | Or.inr (Or.inl ⟨hu, hv, hdom⟩) =>
    exact Or.inr (Or.inl ⟨QPair.pos_congr d1 h.1 hu,
      QPair.lt_congr d1 h.2 (QPair.eq_refl QPair.zero) hv,
      QPair.lt_congr d1 (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.mul_congr d1 h.2 h.2))
        (QPair.mul_congr d1 h.1 h.1) hdom⟩)
  | Or.inr (Or.inr ⟨hu, hv, hdom⟩) =>
    exact Or.inr (Or.inr ⟨QPair.lt_congr d1 h.1 (QPair.eq_refl QPair.zero) hu,
      QPair.pos_congr d1 h.2 hv,
      QPair.lt_congr d1 (QPair.mul_congr d1 h.1 h.1)
        (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.mul_congr d1 h.2 h.2)) hdom⟩)

theorem lt_congr (d1 d2 : Nat) {x1 x2 y1 y2 : QQuad} (hx : eq x1 x2) (hy : eq y1 y2)
    (h : lt d1 d2 x1 y1) : lt d1 d2 x2 y2 :=
  pos_congr d1 d2 (sub_congr hy hx) h

theorem pos_not_zero (d1 d2 : Nat) (x : QQuad) (h : Pos d1 d2 x) : ¬ eq x zero := by
  intro hz
  have hz' : Pos d1 d2 zero := pos_congr d1 d2 hz h
  match hz' with
  | Or.inl ⟨_, _, Or.inl hpu⟩ => exact QPair.pos_not_zero d1 QPair.zero hpu (QPair.eq_refl QPair.zero)
  | Or.inl ⟨_, _, Or.inr hpv⟩ => exact QPair.pos_not_zero d1 QPair.zero hpv (QPair.eq_refl QPair.zero)
  | Or.inr (Or.inl ⟨hpu, _, _⟩) => exact QPair.pos_not_zero d1 QPair.zero hpu (QPair.eq_refl QPair.zero)
  | Or.inr (Or.inr ⟨_, hpv, _⟩) => exact QPair.pos_not_zero d1 QPair.zero hpv (QPair.eq_refl QPair.zero)

theorem pos_trichotomy {d1 d2 : Nat} (hi : IndepPair d1 d2) (z : QQuad) :
    Pos d1 d2 z ∨ eq z zero ∨ Pos d1 d2 (neg z) := by
  let D2 := QPair.emb (QRat.ofNat d2)
  have hsq_ne : ∀ (u v : QPair), ¬ QPair.eq v QPair.zero →
      ¬ QPair.eq (QPair.mul d1 u u) (QPair.mul d1 D2 (QPair.mul d1 v v)) := by
    intro u v hv hsq
    have hnorm : QPair.eq (norm2 d1 d2 ⟨u, v⟩) QPair.zero :=
      QPair.eq_trans (QPair.sub_congr hsq (QPair.eq_refl _)) (QPair.sub_self _)
    exact hv ((norm2_eq_zero_iff hi ⟨u, v⟩).mp hnorm).2
  match QPair.pos_trichotomy hi.hd1 z.u, QPair.pos_trichotomy hi.hd1 z.v with
  | Or.inr (Or.inl hu0), Or.inr (Or.inl hv0) => exact Or.inr (Or.inl ⟨hu0, hv0⟩)
  | Or.inl hpu, Or.inr (Or.inl hv0) =>
    exact Or.inl (Or.inl ⟨Or.inl hpu, Or.inr hv0, Or.inl hpu⟩)
  | Or.inr (Or.inl hu0), Or.inl hpv =>
    exact Or.inl (Or.inl ⟨Or.inr hu0, Or.inl hpv, Or.inr hpv⟩)
  | Or.inl hpu, Or.inl hpv =>
    exact Or.inl (Or.inl ⟨Or.inl hpu, Or.inl hpv, Or.inl hpu⟩)
  | Or.inr (Or.inr hnu), Or.inr (Or.inl hv0) =>
    exact Or.inr (Or.inr (Or.inl ⟨Or.inl hnu, Or.inr (QPair.neg_congr hv0), Or.inl hnu⟩))
  | Or.inr (Or.inl hu0), Or.inr (Or.inr hnv) =>
    exact Or.inr (Or.inr (Or.inl ⟨Or.inr (QPair.neg_congr hu0), Or.inl hnv, Or.inr hnv⟩))
  | Or.inr (Or.inr hnu), Or.inr (Or.inr hnv) =>
    exact Or.inr (Or.inr (Or.inl ⟨Or.inl hnu, Or.inl hnv, Or.inl hnu⟩))
  | Or.inl hpu, Or.inr (Or.inr hnv) =>
    have hvlt : QPair.lt d1 z.v QPair.zero := (QPair.neg_pos_iff d1 z.v).mp hnv
    have hvne : ¬ QPair.eq z.v QPair.zero := fun h0 =>
      QPair.pos_not_zero d1 (QPair.neg z.v) hnv (QPair.neg_congr h0)
    match QPair.trichotomy hi.hd1 (QPair.mul d1 D2 (QPair.mul d1 z.v z.v)) (QPair.mul d1 z.u z.u) with
    | Or.inl hdom => exact Or.inl (Or.inr (Or.inl ⟨hpu, hvlt, hdom⟩))
    | Or.inr (Or.inl heq) => exact False.elim (hsq_ne z.u z.v hvne (QPair.eq_symm heq))
    | Or.inr (Or.inr hdom) =>
      have hult : QPair.lt d1 (QPair.neg z.u) QPair.zero :=
        (QPair.neg_lt_neg_iff d1 QPair.zero z.u).mpr ((QPair.pos_iff_zero_lt d1 z.u).mp hpu)
      have hdom' : QPair.lt d1 (QPair.mul d1 (QPair.neg z.u) (QPair.neg z.u))
                               (QPair.mul d1 D2 (QPair.mul d1 (QPair.neg z.v) (QPair.neg z.v))) :=
        QPair.lt_congr d1 (QPair.eq_symm (QPair.neg_mul_neg d1 z.u z.u))
          (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.eq_symm (QPair.neg_mul_neg d1 z.v z.v))) hdom
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hult, hnv, hdom'⟩)))
  | Or.inr (Or.inr hnu), Or.inl hpv =>
    have hult : QPair.lt d1 z.u QPair.zero := (QPair.neg_pos_iff d1 z.u).mp hnu
    have hvne : ¬ QPair.eq z.v QPair.zero := QPair.pos_not_zero d1 z.v hpv
    match QPair.trichotomy hi.hd1 (QPair.mul d1 z.u z.u) (QPair.mul d1 D2 (QPair.mul d1 z.v z.v)) with
    | Or.inl hdom => exact Or.inl (Or.inr (Or.inr ⟨hult, hpv, hdom⟩))
    | Or.inr (Or.inl heq) => exact False.elim (hsq_ne z.u z.v hvne heq)
    | Or.inr (Or.inr hdom) =>
      have hvlt : QPair.lt d1 (QPair.neg z.v) QPair.zero :=
        (QPair.neg_lt_neg_iff d1 QPair.zero z.v).mpr ((QPair.pos_iff_zero_lt d1 z.v).mp hpv)
      have hdom' : QPair.lt d1 (QPair.mul d1 D2 (QPair.mul d1 (QPair.neg z.v) (QPair.neg z.v)))
                               (QPair.mul d1 (QPair.neg z.u) (QPair.neg z.u)) :=
        QPair.lt_congr d1 (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.eq_symm (QPair.neg_mul_neg d1 z.v z.v)))
          (QPair.eq_symm (QPair.neg_mul_neg d1 z.u z.u)) hdom
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hnu, hvlt, hdom'⟩)))

theorem dominance_mul_lt {d1 : Nat} (hd1 : NoRatSqrt d1) (d2 : Nat) {U B A V : QPair}
    (hU : QPair.Pos d1 U) (hB : QPair.Pos d1 B) (_ : QPair.Pos d1 A) (hV : QPair.Pos d1 V)
    (h1 : QPair.lt d1 (QPair.mul d1 (QPair.emb (QRat.ofNat d2)) (QPair.mul d1 B B)) (QPair.mul d1 U U))
    (h2 : QPair.lt d1 (QPair.mul d1 A A) (QPair.mul d1 (QPair.emb (QRat.ofNat d2)) (QPair.mul d1 V V))) :
    QPair.lt d1 (QPair.mul d1 A B) (QPair.mul d1 U V) := by
  let D2 := QPair.emb (QRat.ofNat d2)
  have hsum : QPair.Pos d1
      (QPair.add (QPair.mul d1 (QPair.sub (QPair.mul d1 U U) (QPair.mul d1 D2 (QPair.mul d1 B B))) (QPair.mul d1 V V))
                 (QPair.mul d1 (QPair.sub (QPair.mul d1 D2 (QPair.mul d1 V V)) (QPair.mul d1 A A)) (QPair.mul d1 B B))) :=
    QPair.pos_add hd1 (QPair.mul_pos hd1 h1 (QPair.mul_pos hd1 hV hV))
                      (QPair.mul_pos hd1 h2 (QPair.mul_pos hd1 hB hB))
  have hid : QPair.eq
      (QPair.add (QPair.mul d1 (QPair.sub (QPair.mul d1 U U) (QPair.mul d1 D2 (QPair.mul d1 B B))) (QPair.mul d1 V V))
                 (QPair.mul d1 (QPair.sub (QPair.mul d1 D2 (QPair.mul d1 V V)) (QPair.mul d1 A A)) (QPair.mul d1 B B)))
      (QPair.sub (QPair.mul d1 (QPair.mul d1 U V) (QPair.mul d1 U V))
                 (QPair.mul d1 (QPair.mul d1 A B) (QPair.mul d1 A B))) := by
    have t1 := QPair.sub_mul d1 (QPair.mul d1 U U) (QPair.mul d1 D2 (QPair.mul d1 B B)) (QPair.mul d1 V V)
    have t2 := QPair.sub_mul d1 (QPair.mul d1 D2 (QPair.mul d1 V V)) (QPair.mul d1 A A) (QPair.mul d1 B B)
    have midEq : QPair.eq (QPair.mul d1 (QPair.mul d1 D2 (QPair.mul d1 B B)) (QPair.mul d1 V V))
                          (QPair.mul d1 (QPair.mul d1 D2 (QPair.mul d1 V V)) (QPair.mul d1 B B)) :=
      QPair.eq_trans (QPair.mul_assoc d1 D2 (QPair.mul d1 B B) (QPair.mul d1 V V))
        (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.mul_comm d1 (QPair.mul d1 B B) (QPair.mul d1 V V)))
          (QPair.eq_symm (QPair.mul_assoc d1 D2 (QPair.mul d1 V V) (QPair.mul d1 B B))))
    have t3 := QPair.eq_trans (QPair.add_congr t1 t2)
      (QPair.eq_trans (QPair.add_congr (QPair.sub_congr (QPair.eq_refl _) midEq) (QPair.eq_refl _))
        (QPair.sub_cancel_mid _ _ _))
    exact QPair.eq_trans t3
      (QPair.sub_congr (QPair.eq_symm (QPair.mul_mul_mul_comm d1 U V U V))
        (QPair.eq_symm (QPair.mul_mul_mul_comm d1 A B A B)))
  exact QPair.lt_of_sq_lt_sq hd1 (Or.inl (QPair.mul_pos hd1 hU hV)) (QPair.pos_congr d1 hid hsum)

theorem sq_add_bound_lt {d1 : Nat} (hd1 : NoRatSqrt d1) (d2 : Nat) {p1 q1 p2 q2 : QPair}
    (_ : QPair.nonneg d1 p1) (hq1 : QPair.nonneg d1 q1)
    (_ : QPair.nonneg d1 p2) (hq2 : QPair.nonneg d1 q2)
    (h1 : QPair.le d1 (QPair.mul d1 p1 p1) (QPair.mul d1 (QPair.emb (QRat.ofNat d2)) (QPair.mul d1 q1 q1)))
    (h2 : QPair.lt d1 (QPair.mul d1 p2 p2) (QPair.mul d1 (QPair.emb (QRat.ofNat d2)) (QPair.mul d1 q2 q2))) :
    QPair.lt d1 (QPair.mul d1 (QPair.add p1 p2) (QPair.add p1 p2))
                (QPair.mul d1 (QPair.emb (QRat.ofNat d2)) (QPair.mul d1 (QPair.add q1 q2) (QPair.add q1 q2))) := by
  let D2 := QPair.emb (QRat.ofNat d2)
  have hD2_nn : QPair.nonneg d1 D2 := QPair.nonneg_emb_of_nonneg d1 (QRat.ofNat_nonneg d2)
  have h2_nn : QPair.nonneg d1 (QPair.emb (QRat.ofNat 2)) := QPair.nonneg_emb_of_nonneg d1 (QRat.ofNat_nonneg 2)
  have hcross_sq : QPair.le d1 (QPair.mul d1 (QPair.mul d1 p1 p2) (QPair.mul d1 p1 p2))
                               (QPair.mul d1 (QPair.mul d1 D2 (QPair.mul d1 q1 q2)) (QPair.mul d1 D2 (QPair.mul d1 q1 q2))) := by
    have m1 := QPair.mul_le_mul_of_nonneg_right hd1 (QPair.sq_nonneg hd1 p2) h1
    have m2 : QPair.le d1 (QPair.mul d1 (QPair.mul d1 D2 (QPair.mul d1 q1 q1)) (QPair.mul d1 p2 p2))
                          (QPair.mul d1 (QPair.mul d1 D2 (QPair.mul d1 q1 q1)) (QPair.mul d1 D2 (QPair.mul d1 q2 q2))) :=
      QPair.le_congr d1 (QPair.mul_comm d1 _ _) (QPair.mul_comm d1 _ _)
        (QPair.mul_le_mul_of_nonneg_right hd1 (QPair.mul_nonneg hd1 hD2_nn (QPair.sq_nonneg hd1 q1)) (Or.inl h2))
    have eL := QPair.mul_mul_mul_comm d1 p1 p2 p1 p2
    have eR : QPair.eq (QPair.mul d1 (QPair.mul d1 D2 (QPair.mul d1 q1 q1)) (QPair.mul d1 D2 (QPair.mul d1 q2 q2)))
                       (QPair.mul d1 (QPair.mul d1 D2 (QPair.mul d1 q1 q2)) (QPair.mul d1 D2 (QPair.mul d1 q1 q2))) :=
      QPair.eq_trans (QPair.mul_mul_mul_comm d1 D2 (QPair.mul d1 q1 q1) D2 (QPair.mul d1 q2 q2))
        (QPair.eq_trans
          (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.eq_symm (QPair.mul_mul_mul_comm d1 q1 q2 q1 q2)))
          (QPair.eq_symm (QPair.mul_mul_mul_comm d1 D2 (QPair.mul d1 q1 q2) D2 (QPair.mul d1 q1 q2))))
    exact QPair.le_congr d1 (QPair.eq_symm eL) eR (QPair.le_trans hd1 m1 m2)
  have hcross : QPair.le d1 (QPair.mul d1 p1 p2) (QPair.mul d1 D2 (QPair.mul d1 q1 q2)) :=
    QPair.le_of_sq_le hd1 (QPair.mul_nonneg hd1 hD2_nn (QPair.mul_nonneg hd1 hq1 hq2)) hcross_sq
  have h2cross : QPair.le d1 (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 p1 p2))
                             (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 D2 (QPair.mul d1 q1 q2))) :=
    QPair.le_congr d1 (QPair.mul_comm d1 _ _) (QPair.mul_comm d1 _ _)
      (QPair.mul_le_mul_of_nonneg_right hd1 h2_nn hcross)
  have hpart := QPair.le_trans hd1 (QPair.add_le_add_right d1 _ h1) (QPair.add_le_add_left d1 _ h2cross)
  have htot := QPair.lt_of_le_of_lt hd1 (QPair.add_le_add_right d1 _ hpart) (QPair.add_lt_add_left d1 _ h2)
  have eR : QPair.eq
      (QPair.add (QPair.add (QPair.mul d1 D2 (QPair.mul d1 q1 q1))
                            (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 D2 (QPair.mul d1 q1 q2))))
                 (QPair.mul d1 D2 (QPair.mul d1 q2 q2)))
      (QPair.mul d1 D2 (QPair.mul d1 (QPair.add q1 q2) (QPair.add q1 q2))) := by
    have s1 := QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.sq_add d1 q1 q2)
    have s2 := QPair.mul_add d1 D2
      (QPair.add (QPair.mul d1 q1 q1) (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 q1 q2)))
      (QPair.mul d1 q2 q2)
    have s3 := QPair.add_congr
      (QPair.mul_add d1 D2 (QPair.mul d1 q1 q1) (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 q1 q2)))
      (QPair.eq_refl (QPair.mul d1 D2 (QPair.mul d1 q2 q2)))
    have s4 := QPair.add_congr
      (QPair.add_congr (QPair.eq_refl (QPair.mul d1 D2 (QPair.mul d1 q1 q1)))
        (QPair.mul_left_comm d1 D2 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 q1 q2)))
      (QPair.eq_refl (QPair.mul d1 D2 (QPair.mul d1 q2 q2)))
    exact QPair.eq_symm (QPair.eq_trans s1 (QPair.eq_trans s2 (QPair.eq_trans s3 s4)))
  exact QPair.lt_congr d1 (QPair.eq_symm (QPair.sq_add d1 p1 p2)) eR htot

theorem sq_add_bound_gt {d1 : Nat} (hd1 : NoRatSqrt d1) (d2 : Nat) {p1 q1 p2 q2 : QPair}
    (hp1 : QPair.nonneg d1 p1) (_ : QPair.nonneg d1 q1)
    (hp2 : QPair.nonneg d1 p2) (_ : QPair.nonneg d1 q2)
    (h1 : QPair.le d1 (QPair.mul d1 (QPair.emb (QRat.ofNat d2)) (QPair.mul d1 q1 q1)) (QPair.mul d1 p1 p1))
    (h2 : QPair.lt d1 (QPair.mul d1 (QPair.emb (QRat.ofNat d2)) (QPair.mul d1 q2 q2)) (QPair.mul d1 p2 p2)) :
    QPair.lt d1 (QPair.mul d1 (QPair.emb (QRat.ofNat d2)) (QPair.mul d1 (QPair.add q1 q2) (QPair.add q1 q2)))
                (QPair.mul d1 (QPair.add p1 p2) (QPair.add p1 p2)) := by
  let D2 := QPair.emb (QRat.ofNat d2)
  have hD2_nn : QPair.nonneg d1 D2 := QPair.nonneg_emb_of_nonneg d1 (QRat.ofNat_nonneg d2)
  have h2_nn : QPair.nonneg d1 (QPair.emb (QRat.ofNat 2)) := QPair.nonneg_emb_of_nonneg d1 (QRat.ofNat_nonneg 2)
  have hcross_sq : QPair.le d1 (QPair.mul d1 (QPair.mul d1 D2 (QPair.mul d1 q1 q2)) (QPair.mul d1 D2 (QPair.mul d1 q1 q2)))
                               (QPair.mul d1 (QPair.mul d1 p1 p2) (QPair.mul d1 p1 p2)) := by
    have m1 := QPair.mul_le_mul_of_nonneg_right hd1 (QPair.mul_nonneg hd1 hD2_nn (QPair.sq_nonneg hd1 q2)) h1
    have m2 : QPair.le d1 (QPair.mul d1 (QPair.mul d1 p1 p1) (QPair.mul d1 D2 (QPair.mul d1 q2 q2)))
                          (QPair.mul d1 (QPair.mul d1 p1 p1) (QPair.mul d1 p2 p2)) :=
      QPair.le_congr d1 (QPair.mul_comm d1 _ _) (QPair.mul_comm d1 _ _)
        (QPair.mul_le_mul_of_nonneg_right hd1 (QPair.sq_nonneg hd1 p1) (Or.inl h2))
    have eL : QPair.eq (QPair.mul d1 (QPair.mul d1 D2 (QPair.mul d1 q1 q1)) (QPair.mul d1 D2 (QPair.mul d1 q2 q2)))
                       (QPair.mul d1 (QPair.mul d1 D2 (QPair.mul d1 q1 q2)) (QPair.mul d1 D2 (QPair.mul d1 q1 q2))) :=
      QPair.eq_trans (QPair.mul_mul_mul_comm d1 D2 (QPair.mul d1 q1 q1) D2 (QPair.mul d1 q2 q2))
        (QPair.eq_trans
          (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.eq_symm (QPair.mul_mul_mul_comm d1 q1 q2 q1 q2)))
          (QPair.eq_symm (QPair.mul_mul_mul_comm d1 D2 (QPair.mul d1 q1 q2) D2 (QPair.mul d1 q1 q2))))
    have eR := QPair.mul_mul_mul_comm d1 p1 p2 p1 p2
    exact QPair.le_congr d1 eL (QPair.eq_symm eR) (QPair.le_trans hd1 m1 m2)
  have hcross : QPair.le d1 (QPair.mul d1 D2 (QPair.mul d1 q1 q2)) (QPair.mul d1 p1 p2) :=
    QPair.le_of_sq_le hd1 (QPair.mul_nonneg hd1 hp1 hp2) hcross_sq
  have h2cross : QPair.le d1 (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 D2 (QPair.mul d1 q1 q2)))
                             (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 p1 p2)) :=
    QPair.le_congr d1 (QPair.mul_comm d1 _ _) (QPair.mul_comm d1 _ _)
      (QPair.mul_le_mul_of_nonneg_right hd1 h2_nn hcross)
  have hpart := QPair.le_trans hd1 (QPair.add_le_add_right d1 _ h1) (QPair.add_le_add_left d1 _ h2cross)
  have htot := QPair.lt_of_le_of_lt hd1 (QPair.add_le_add_right d1 _ hpart) (QPair.add_lt_add_left d1 _ h2)
  have eL : QPair.eq
      (QPair.add (QPair.add (QPair.mul d1 D2 (QPair.mul d1 q1 q1))
                            (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 D2 (QPair.mul d1 q1 q2))))
                 (QPair.mul d1 D2 (QPair.mul d1 q2 q2)))
      (QPair.mul d1 D2 (QPair.mul d1 (QPair.add q1 q2) (QPair.add q1 q2))) := by
    have s1 := QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.sq_add d1 q1 q2)
    have s2 := QPair.mul_add d1 D2
      (QPair.add (QPair.mul d1 q1 q1) (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 q1 q2)))
      (QPair.mul d1 q2 q2)
    have s3 := QPair.add_congr
      (QPair.mul_add d1 D2 (QPair.mul d1 q1 q1) (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 q1 q2)))
      (QPair.eq_refl (QPair.mul d1 D2 (QPair.mul d1 q2 q2)))
    have s4 := QPair.add_congr
      (QPair.add_congr (QPair.eq_refl (QPair.mul d1 D2 (QPair.mul d1 q1 q1)))
        (QPair.mul_left_comm d1 D2 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 q1 q2)))
      (QPair.eq_refl (QPair.mul d1 D2 (QPair.mul d1 q2 q2)))
    exact QPair.eq_symm (QPair.eq_trans s1 (QPair.eq_trans s2 (QPair.eq_trans s3 s4)))
  exact QPair.lt_congr d1 eL (QPair.eq_symm (QPair.sq_add d1 p1 p2)) htot

theorem pos_add_nonneg_left {d1 : Nat} (hd1 : NoRatSqrt d1) (d2 : Nat) {x y : QQuad}
    (hxu : QPair.nonneg d1 x.u) (hxv : QPair.nonneg d1 x.v) (hy : Pos d1 d2 y) :
    Pos d1 d2 (add x y) := by
  let D2 := QPair.emb (QRat.ofNat d2)
  have hD2_nn : QPair.nonneg d1 D2 := QPair.nonneg_emb_of_nonneg d1 (QRat.ofNat_nonneg d2)
  match hy with
  | Or.inl ⟨hyu, hyv, hyuv⟩ =>
    exact Or.inl ⟨QPair.nonneg_add hd1 hxu hyu, QPair.nonneg_add hd1 hxv hyv,
      match hyuv with
      | Or.inl hpu => Or.inl (QPair.pos_congr d1 (QPair.add_comm y.u x.u) (QPair.pos_add_nonneg hd1 hpu hxu))
      | Or.inr hpv => Or.inr (QPair.pos_congr d1 (QPair.add_comm y.v x.v) (QPair.pos_add_nonneg hd1 hpv hxv))⟩
  | Or.inr (Or.inl ⟨hyu, hyv, hdom⟩) =>
    have hpu : QPair.Pos d1 (QPair.add x.u y.u) :=
      QPair.pos_congr d1 (QPair.add_comm y.u x.u) (QPair.pos_add_nonneg hd1 hyu hxu)
    match QPair.pos_trichotomy hd1 (QPair.add x.v y.v) with
    | Or.inr (Or.inl hv0) => exact Or.inl ⟨Or.inl hpu, Or.inr hv0, Or.inl hpu⟩
    | Or.inl hpv => exact Or.inl ⟨Or.inl hpu, Or.inl hpv, Or.inl hpu⟩
    | Or.inr (Or.inr hnv) =>
      have hvlt : QPair.lt d1 (QPair.add x.v y.v) QPair.zero := (QPair.neg_pos_iff d1 _).mp hnv
      have hnv_le : QPair.le d1 (QPair.neg (QPair.add x.v y.v)) (QPair.neg y.v) := by
        have h1 : QPair.le d1 y.v (QPair.add x.v y.v) :=
          QPair.le_congr d1 (QPair.zero_add y.v) (QPair.eq_refl _)
            (QPair.add_le_add_right d1 y.v ((QPair.nonneg_iff_zero_le d1 x.v).mp hxv))
        exact match h1 with
          | Or.inl hlt => Or.inl ((QPair.neg_lt_neg_iff d1 y.v (QPair.add x.v y.v)).mpr hlt)
          | Or.inr heq => Or.inr (QPair.neg_congr (QPair.eq_symm heq))
      have hsqv : QPair.le d1 (QPair.mul d1 (QPair.add x.v y.v) (QPair.add x.v y.v)) (QPair.mul d1 y.v y.v) :=
        QPair.le_congr d1 (QPair.neg_mul_neg d1 _ _) (QPair.neg_mul_neg d1 _ _)
          (QPair.sq_le_sq_of_nonneg hd1 (Or.inl hnv) hnv_le)
      have hyu_le : QPair.le d1 y.u (QPair.add x.u y.u) :=
        QPair.le_congr d1 (QPair.zero_add y.u) (QPair.eq_refl _)
          (QPair.add_le_add_right d1 y.u ((QPair.nonneg_iff_zero_le d1 x.u).mp hxu))
      have hsqu : QPair.le d1 (QPair.mul d1 y.u y.u) (QPair.mul d1 (QPair.add x.u y.u) (QPair.add x.u y.u)) :=
        QPair.sq_le_sq_of_nonneg hd1 (Or.inl hyu) hyu_le
      have hdv : QPair.le d1 (QPair.mul d1 D2 (QPair.mul d1 (QPair.add x.v y.v) (QPair.add x.v y.v)))
                             (QPair.mul d1 D2 (QPair.mul d1 y.v y.v)) :=
        QPair.le_congr d1 (QPair.mul_comm d1 _ _) (QPair.mul_comm d1 _ _)
          (QPair.mul_le_mul_of_nonneg_right hd1 hD2_nn hsqv)
      exact Or.inr (Or.inl ⟨hpu, hvlt, QPair.lt_of_le_of_lt hd1 hdv (QPair.lt_of_lt_of_le hd1 hdom hsqu)⟩)
  | Or.inr (Or.inr ⟨hyu, hyv, hdom⟩) =>
    have hpv : QPair.Pos d1 (QPair.add x.v y.v) :=
      QPair.pos_congr d1 (QPair.add_comm y.v x.v) (QPair.pos_add_nonneg hd1 hyv hxv)
    match QPair.pos_trichotomy hd1 (QPair.add x.u y.u) with
    | Or.inr (Or.inl hu0) => exact Or.inl ⟨Or.inr hu0, Or.inl hpv, Or.inr hpv⟩
    | Or.inl hpu => exact Or.inl ⟨Or.inl hpu, Or.inl hpv, Or.inr hpv⟩
    | Or.inr (Or.inr hnu) =>
      have hult : QPair.lt d1 (QPair.add x.u y.u) QPair.zero := (QPair.neg_pos_iff d1 _).mp hnu
      have hnu_le : QPair.le d1 (QPair.neg (QPair.add x.u y.u)) (QPair.neg y.u) := by
        have h1 : QPair.le d1 y.u (QPair.add x.u y.u) :=
          QPair.le_congr d1 (QPair.zero_add y.u) (QPair.eq_refl _)
            (QPair.add_le_add_right d1 y.u ((QPair.nonneg_iff_zero_le d1 x.u).mp hxu))
        exact match h1 with
          | Or.inl hlt => Or.inl ((QPair.neg_lt_neg_iff d1 y.u (QPair.add x.u y.u)).mpr hlt)
          | Or.inr heq => Or.inr (QPair.neg_congr (QPair.eq_symm heq))
      have hsqu : QPair.le d1 (QPair.mul d1 (QPair.add x.u y.u) (QPair.add x.u y.u)) (QPair.mul d1 y.u y.u) :=
        QPair.le_congr d1 (QPair.neg_mul_neg d1 _ _) (QPair.neg_mul_neg d1 _ _)
          (QPair.sq_le_sq_of_nonneg hd1 (Or.inl hnu) hnu_le)
      have hyv_le : QPair.le d1 y.v (QPair.add x.v y.v) :=
        QPair.le_congr d1 (QPair.zero_add y.v) (QPair.eq_refl _)
          (QPair.add_le_add_right d1 y.v ((QPair.nonneg_iff_zero_le d1 x.v).mp hxv))
      have hsqv : QPair.le d1 (QPair.mul d1 y.v y.v) (QPair.mul d1 (QPair.add x.v y.v) (QPair.add x.v y.v)) :=
        QPair.sq_le_sq_of_nonneg hd1 (Or.inl hyv) hyv_le
      have hdv : QPair.le d1 (QPair.mul d1 D2 (QPair.mul d1 y.v y.v))
                             (QPair.mul d1 D2 (QPair.mul d1 (QPair.add x.v y.v) (QPair.add x.v y.v))) :=
        QPair.le_congr d1 (QPair.mul_comm d1 _ _) (QPair.mul_comm d1 _ _)
          (QPair.mul_le_mul_of_nonneg_right hd1 hD2_nn hsqv)
      exact Or.inr (Or.inr ⟨hult, hpv, QPair.lt_of_le_of_lt hd1 hsqu (QPair.lt_of_lt_of_le hd1 hdom hdv)⟩)

theorem pos_add_mixed {d1 : Nat} (hd1 : NoRatSqrt d1) (d2 : Nat) {U B A V : QPair}
    (hU : QPair.Pos d1 U) (hB : QPair.Pos d1 B) (hA : QPair.Pos d1 A) (hV : QPair.Pos d1 V)
    (h1 : QPair.lt d1 (QPair.mul d1 (QPair.emb (QRat.ofNat d2)) (QPair.mul d1 B B)) (QPair.mul d1 U U))
    (h2 : QPair.lt d1 (QPair.mul d1 A A) (QPair.mul d1 (QPair.emb (QRat.ofNat d2)) (QPair.mul d1 V V))) :
    Pos d1 d2 ⟨QPair.sub U A, QPair.sub V B⟩ := by
  let D2 := QPair.emb (QRat.ofNat d2)
  have hUV : QPair.lt d1 (QPair.mul d1 A B) (QPair.mul d1 U V) := dominance_mul_lt hd1 d2 hU hB hA hV h1 h2
  match QPair.trichotomy hd1 A U, QPair.trichotomy hd1 B V with
  | Or.inl hAU, Or.inl hBV =>
    exact Or.inl ⟨Or.inl hAU, Or.inl hBV, Or.inl hAU⟩
  | Or.inl hAU, Or.inr (Or.inl hBV) =>
    have h0 : QPair.eq (QPair.sub V B) QPair.zero :=
      QPair.eq_trans (QPair.sub_congr (QPair.eq_symm hBV) (QPair.eq_refl B)) (QPair.sub_self B)
    exact Or.inl ⟨Or.inl hAU, Or.inr h0, Or.inl hAU⟩
  | Or.inr (Or.inl hAU), Or.inl hBV =>
    have h0 : QPair.eq (QPair.sub U A) QPair.zero :=
      QPair.eq_trans (QPair.sub_congr (QPair.eq_symm hAU) (QPair.eq_refl A)) (QPair.sub_self A)
    exact Or.inl ⟨Or.inr h0, Or.inl hBV, Or.inr hBV⟩
  | Or.inr (Or.inl hAU), Or.inr (Or.inl hBV) =>
    exact False.elim (QPair.lt_irrefl d1 (QPair.mul d1 U V)
      (QPair.lt_congr d1 (QPair.mul_congr d1 hAU hBV) (QPair.eq_refl _) hUV))
  | Or.inr (Or.inl hAU), Or.inr (Or.inr hVB) =>
    have hlt := QPair.lt_congr d1 (QPair.mul_congr d1 hAU (QPair.eq_refl V))
      (QPair.eq_refl (QPair.mul d1 A B)) (QPair.mul_lt_mul_of_pos_left hd1 hA hVB)
    exact False.elim (QPair.lt_irrefl d1 (QPair.mul d1 A B) (QPair.lt_trans hd1 hUV hlt))
  | Or.inr (Or.inr hUA), Or.inr (Or.inl hBV) =>
    have hlt := QPair.lt_congr d1 (QPair.mul_congr d1 (QPair.eq_refl U) hBV)
      (QPair.eq_refl (QPair.mul d1 A B)) (QPair.mul_lt_mul_of_pos_right hd1 hB hUA)
    exact False.elim (QPair.lt_irrefl d1 (QPair.mul d1 A B) (QPair.lt_trans hd1 hUV hlt))
  | Or.inr (Or.inr hUA), Or.inr (Or.inr hVB) =>
    have hlt := QPair.lt_trans hd1 (QPair.mul_lt_mul_of_pos_right hd1 hV hUA)
      (QPair.mul_lt_mul_of_pos_left hd1 hA hVB)
    exact False.elim (QPair.lt_irrefl d1 (QPair.mul d1 A B) (QPair.lt_trans hd1 hUV hlt))
  | Or.inl hAU, Or.inr (Or.inr hVB) =>
    have hvlt : QPair.lt d1 (QPair.sub V B) QPair.zero :=
      (QPair.neg_pos_iff d1 (QPair.sub V B)).mp (QPair.pos_congr d1 (QPair.eq_symm (QPair.neg_sub V B)) hVB)
    have hdom : QPair.lt d1 (QPair.mul d1 D2 (QPair.mul d1 (QPair.sub B V) (QPair.sub B V)))
                            (QPair.mul d1 (QPair.sub U A) (QPair.sub U A)) := by
      match QPair.trichotomy hd1 (QPair.mul d1 D2 (QPair.mul d1 (QPair.sub B V) (QPair.sub B V)))
                                 (QPair.mul d1 (QPair.sub U A) (QPair.sub U A)) with
      | Or.inl hlt => exact hlt
      | Or.inr hge =>
        have hle : QPair.le d1 (QPair.mul d1 (QPair.sub U A) (QPair.sub U A))
                               (QPair.mul d1 D2 (QPair.mul d1 (QPair.sub B V) (QPair.sub B V))) :=
          match hge with
          | Or.inl heq => Or.inr (QPair.eq_symm heq)
          | Or.inr hgt => Or.inl hgt
        have hbad := sq_add_bound_lt hd1 d2 (Or.inl hAU) (Or.inl hVB) (Or.inl hA) (Or.inl hV) hle h2
        have hbad' : QPair.lt d1 (QPair.mul d1 U U) (QPair.mul d1 D2 (QPair.mul d1 B B)) :=
          QPair.lt_congr d1 (QPair.mul_congr d1 (QPair.sub_add_cancel U A) (QPair.sub_add_cancel U A))
            (QPair.mul_congr d1 (QPair.eq_refl D2)
              (QPair.mul_congr d1 (QPair.sub_add_cancel B V) (QPair.sub_add_cancel B V))) hbad
        exact False.elim (QPair.lt_irrefl d1 (QPair.mul d1 U U) (QPair.lt_trans hd1 hbad' h1))
    have hdom' : QPair.lt d1 (QPair.mul d1 D2 (QPair.mul d1 (QPair.sub V B) (QPair.sub V B)))
                             (QPair.mul d1 (QPair.sub U A) (QPair.sub U A)) :=
      QPair.lt_congr d1
        (QPair.mul_congr d1 (QPair.eq_refl D2)
          (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_symm (QPair.neg_sub V B)) (QPair.eq_symm (QPair.neg_sub V B)))
            (QPair.neg_mul_neg d1 (QPair.sub V B) (QPair.sub V B))))
        (QPair.eq_refl _) hdom
    exact Or.inr (Or.inl ⟨hAU, hvlt, hdom'⟩)
  | Or.inr (Or.inr hUA), Or.inl hBV =>
    have hult : QPair.lt d1 (QPair.sub U A) QPair.zero :=
      (QPair.neg_pos_iff d1 (QPair.sub U A)).mp (QPair.pos_congr d1 (QPair.eq_symm (QPair.neg_sub U A)) hUA)
    have hdom : QPair.lt d1 (QPair.mul d1 (QPair.sub A U) (QPair.sub A U))
                            (QPair.mul d1 D2 (QPair.mul d1 (QPair.sub V B) (QPair.sub V B))) := by
      match QPair.trichotomy hd1 (QPair.mul d1 (QPair.sub A U) (QPair.sub A U))
                                 (QPair.mul d1 D2 (QPair.mul d1 (QPair.sub V B) (QPair.sub V B))) with
      | Or.inl hlt => exact hlt
      | Or.inr hge =>
        have hle : QPair.le d1 (QPair.mul d1 D2 (QPair.mul d1 (QPair.sub V B) (QPair.sub V B)))
                               (QPair.mul d1 (QPair.sub A U) (QPair.sub A U)) :=
          match hge with
          | Or.inl heq => Or.inr (QPair.eq_symm heq)
          | Or.inr hgt => Or.inl hgt
        have hbad := sq_add_bound_gt hd1 d2 (Or.inl hUA) (Or.inl hBV) (Or.inl hU) (Or.inl hB) hle h1
        have hbad' : QPair.lt d1 (QPair.mul d1 D2 (QPair.mul d1 V V)) (QPair.mul d1 A A) :=
          QPair.lt_congr d1
            (QPair.mul_congr d1 (QPair.eq_refl D2)
              (QPair.mul_congr d1 (QPair.sub_add_cancel V B) (QPair.sub_add_cancel V B)))
            (QPair.mul_congr d1 (QPair.sub_add_cancel A U) (QPair.sub_add_cancel A U)) hbad
        exact False.elim (QPair.lt_irrefl d1 (QPair.mul d1 A A) (QPair.lt_trans hd1 h2 hbad'))
    have hdom' : QPair.lt d1 (QPair.mul d1 (QPair.sub U A) (QPair.sub U A))
                             (QPair.mul d1 D2 (QPair.mul d1 (QPair.sub V B) (QPair.sub V B))) :=
      QPair.lt_congr d1
        (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_symm (QPair.neg_sub U A)) (QPair.eq_symm (QPair.neg_sub U A)))
          (QPair.neg_mul_neg d1 (QPair.sub U A) (QPair.sub U A)))
        (QPair.eq_refl _) hdom
    exact Or.inr (Or.inr ⟨hult, hBV, hdom'⟩)

theorem pos_add {d1 : Nat} (hd1 : NoRatSqrt d1) (d2 : Nat) {x y : QQuad}
    (hx : Pos d1 d2 x) (hy : Pos d1 d2 y) : Pos d1 d2 (add x y) := by
  let D2 := QPair.emb (QRat.ofNat d2)
  match hx with
  | Or.inl ⟨hxu, hxv, _⟩ => exact pos_add_nonneg_left hd1 d2 hxu hxv hy
  | Or.inr (Or.inl ⟨hxu, hxv, hxdom⟩) =>
    match hy with
    | Or.inl ⟨hyu, hyv, _⟩ =>
      exact pos_congr d1 d2 (add_comm y x) (pos_add_nonneg_left hd1 d2 hyu hyv (Or.inr (Or.inl ⟨hxu, hxv, hxdom⟩)))
    | Or.inr (Or.inl ⟨hyu, hyv, hydom⟩) =>
      have hpu := QPair.pos_add hd1 hxu hyu
      have hnvx : QPair.Pos d1 (QPair.neg x.v) := (QPair.neg_pos_iff d1 x.v).mpr hxv
      have hnvy : QPair.Pos d1 (QPair.neg y.v) := (QPair.neg_pos_iff d1 y.v).mpr hyv
      have hvlt : QPair.lt d1 (QPair.add x.v y.v) QPair.zero :=
        (QPair.neg_pos_iff d1 (QPair.add x.v y.v)).mp
          (QPair.pos_congr d1 (QPair.eq_symm (QPair.neg_add x.v y.v)) (QPair.pos_add hd1 hnvx hnvy))
      have hxdom' : QPair.le d1 (QPair.mul d1 D2 (QPair.mul d1 (QPair.neg x.v) (QPair.neg x.v))) (QPair.mul d1 x.u x.u) :=
        Or.inl (QPair.lt_congr d1
          (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.eq_symm (QPair.neg_mul_neg d1 x.v x.v)))
          (QPair.eq_refl _) hxdom)
      have hydom' := QPair.lt_congr d1
        (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.eq_symm (QPair.neg_mul_neg d1 y.v y.v)))
        (QPair.eq_refl _) hydom
      have hdom := sq_add_bound_gt hd1 d2 (Or.inl hxu) (Or.inl hnvx) (Or.inl hyu) (Or.inl hnvy) hxdom' hydom'
      have hdom' := QPair.lt_congr d1
        (QPair.mul_congr d1 (QPair.eq_refl D2)
          (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_symm (QPair.neg_add x.v y.v)) (QPair.eq_symm (QPair.neg_add x.v y.v)))
            (QPair.neg_mul_neg d1 (QPair.add x.v y.v) (QPair.add x.v y.v))))
        (QPair.eq_refl _) hdom
      exact Or.inr (Or.inl ⟨hpu, hvlt, hdom'⟩)
    | Or.inr (Or.inr ⟨hyu, hyv, hydom⟩) =>
      have hB : QPair.Pos d1 (QPair.neg x.v) := (QPair.neg_pos_iff d1 x.v).mpr hxv
      have hA : QPair.Pos d1 (QPair.neg y.u) := (QPair.neg_pos_iff d1 y.u).mpr hyu
      have h1 := QPair.lt_congr d1
        (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.eq_symm (QPair.neg_mul_neg d1 x.v x.v)))
        (QPair.eq_refl _) hxdom
      have h2 := QPair.lt_congr d1 (QPair.eq_symm (QPair.neg_mul_neg d1 y.u y.u)) (QPair.eq_refl _) hydom
      have hm := pos_add_mixed hd1 d2 hxu hB hA hyv h1 h2
      have heq : eq ⟨QPair.sub x.u (QPair.neg y.u), QPair.sub y.v (QPair.neg x.v)⟩ (add x y) :=
        ⟨QPair.eq_refl _, QPair.add_comm y.v x.v⟩
      exact pos_congr d1 d2 heq hm
  | Or.inr (Or.inr ⟨hxu, hxv, hxdom⟩) =>
    match hy with
    | Or.inl ⟨hyu, hyv, _⟩ =>
      exact pos_congr d1 d2 (add_comm y x) (pos_add_nonneg_left hd1 d2 hyu hyv (Or.inr (Or.inr ⟨hxu, hxv, hxdom⟩)))
    | Or.inr (Or.inl ⟨hyu, hyv, hydom⟩) =>
      have hB : QPair.Pos d1 (QPair.neg y.v) := (QPair.neg_pos_iff d1 y.v).mpr hyv
      have hA : QPair.Pos d1 (QPair.neg x.u) := (QPair.neg_pos_iff d1 x.u).mpr hxu
      have h1 := QPair.lt_congr d1
        (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.eq_symm (QPair.neg_mul_neg d1 y.v y.v)))
        (QPair.eq_refl _) hydom
      have h2 := QPair.lt_congr d1 (QPair.eq_symm (QPair.neg_mul_neg d1 x.u x.u)) (QPair.eq_refl _) hxdom
      have hm := pos_add_mixed hd1 d2 hyu hB hA hxv h1 h2
      have heq : eq ⟨QPair.sub y.u (QPair.neg x.u), QPair.sub x.v (QPair.neg y.v)⟩ (add x y) :=
        ⟨QPair.add_comm y.u x.u, QPair.eq_refl _⟩
      exact pos_congr d1 d2 heq hm
    | Or.inr (Or.inr ⟨hyu, hyv, hydom⟩) =>
      have hpv := QPair.pos_add hd1 hxv hyv
      have hnux : QPair.Pos d1 (QPair.neg x.u) := (QPair.neg_pos_iff d1 x.u).mpr hxu
      have hnuy : QPair.Pos d1 (QPair.neg y.u) := (QPair.neg_pos_iff d1 y.u).mpr hyu
      have hult : QPair.lt d1 (QPair.add x.u y.u) QPair.zero :=
        (QPair.neg_pos_iff d1 (QPair.add x.u y.u)).mp
          (QPair.pos_congr d1 (QPair.eq_symm (QPair.neg_add x.u y.u)) (QPair.pos_add hd1 hnux hnuy))
      have hxdom' : QPair.le d1 (QPair.mul d1 (QPair.neg x.u) (QPair.neg x.u)) (QPair.mul d1 D2 (QPair.mul d1 x.v x.v)) :=
        Or.inl (QPair.lt_congr d1 (QPair.eq_symm (QPair.neg_mul_neg d1 x.u x.u)) (QPair.eq_refl _) hxdom)
      have hydom' := QPair.lt_congr d1 (QPair.eq_symm (QPair.neg_mul_neg d1 y.u y.u)) (QPair.eq_refl _) hydom
      have hdom := sq_add_bound_lt hd1 d2 (Or.inl hnux) (Or.inl hxv) (Or.inl hnuy) (Or.inl hyv) hxdom' hydom'
      have hdom' := QPair.lt_congr d1
        (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_symm (QPair.neg_add x.u y.u)) (QPair.eq_symm (QPair.neg_add x.u y.u)))
          (QPair.neg_mul_neg d1 (QPair.add x.u y.u) (QPair.add x.u y.u)))
        (QPair.eq_refl _) hdom
      exact Or.inr (Or.inr ⟨hult, hpv, hdom'⟩)

theorem pos_neg_false {d1 : Nat} (hd1 : NoRatSqrt d1) (d2 : Nat) {x : QQuad}
    (hp : Pos d1 d2 x) (hn : Pos d1 d2 (neg x)) : False :=
  pos_not_zero d1 d2 (add x (neg x)) (pos_add hd1 d2 hp hn) (add_neg_self x)

theorem lt_irrefl (d1 d2 : Nat) (x : QQuad) : ¬ lt d1 d2 x x :=
  fun h => pos_not_zero d1 d2 (sub x x) h (sub_self x)

theorem trichotomy {d1 d2 : Nat} (hi : IndepPair d1 d2) (x y : QQuad) :
    lt d1 d2 x y ∨ eq x y ∨ lt d1 d2 y x := by
  match pos_trichotomy hi (sub y x) with
  | Or.inl hp => exact Or.inl hp
  | Or.inr (Or.inl h0) =>
    have hxy : eq y x :=
      eq_trans (eq_symm ⟨QPair.sub_add_cancel y.u x.u, QPair.sub_add_cancel y.v x.v⟩)
        (eq_trans (add_congr h0 (eq_refl x)) (zero_add x))
    exact Or.inr (Or.inl (eq_symm hxy))
  | Or.inr (Or.inr hn) =>
    have heq : eq (neg (sub y x)) (sub x y) := ⟨QPair.neg_sub y.u x.u, QPair.neg_sub y.v x.v⟩
    exact Or.inr (Or.inr (pos_congr d1 d2 heq hn))

theorem lt_trans {d1 : Nat} (hd1 : NoRatSqrt d1) (d2 : Nat) {x y z : QQuad}
    (h1 : lt d1 d2 x y) (h2 : lt d1 d2 y z) : lt d1 d2 x z := by
  have hsum : Pos d1 d2 (add (sub z y) (sub y x)) := pos_add hd1 d2 h2 h1
  have heq : eq (add (sub z y) (sub y x)) (sub z x) :=
    ⟨QPair.sub_cancel_mid z.u y.u x.u, QPair.sub_cancel_mid z.v y.v x.v⟩
  exact pos_congr d1 d2 heq hsum

theorem emb1_lt (d1 d2 : Nat) (u1 u2 : QPair) : QPair.lt d1 u1 u2 ↔ lt d1 d2 (emb1 u1) (emb1 u2) := by
  have hv0 : QPair.eq (QPair.sub QPair.zero QPair.zero) QPair.zero := QPair.sub_self QPair.zero
  constructor
  · intro h
    exact Or.inl ⟨Or.inl h, Or.inr hv0, Or.inl h⟩
  · intro h
    have h' : Pos d1 d2 ⟨QPair.sub u2 u1, QPair.zero⟩ := pos_congr d1 d2 ⟨QPair.eq_refl _, hv0⟩ h
    match h' with
    | Or.inl ⟨_, _, Or.inl hp⟩ => exact hp
    | Or.inl ⟨_, _, Or.inr hp⟩ => exact False.elim (QPair.pos_not_zero d1 QPair.zero hp (QPair.eq_refl QPair.zero))
    | Or.inr (Or.inl ⟨_, hvlt, _⟩) => exact False.elim (QPair.lt_irrefl d1 QPair.zero hvlt)
    | Or.inr (Or.inr ⟨_, hpv, _⟩) => exact False.elim (QPair.pos_not_zero d1 QPair.zero hpv (QPair.eq_refl QPair.zero))

theorem embQ_lt (d1 d2 : Nat) (q1 q2 : QRat) : QRat.lt q1 q2 ↔ lt d1 d2 (embQ q1) (embQ q2) :=
  ⟨fun h => (emb1_lt d1 d2 (QPair.emb q1) (QPair.emb q2)).mp ((QPair.emb_lt d1 q1 q2).mp h),
   fun h => (QPair.emb_lt d1 q1 q2).mpr ((emb1_lt d1 d2 (QPair.emb q1) (QPair.emb q2)).mpr h)⟩

theorem emb2_pos_iff (d1 d2 : Nat) (w : QPair) : QPair.Pos d2 w ↔ Pos d1 d2 (emb2 w) := by
  let D2 := QPair.emb (QRat.ofNat d2)
  have hlt0 : ∀ q : QRat, QRat.lt q QRat.zero ↔ QPair.lt d1 (QPair.emb q) QPair.zero :=
    fun q => QPair.emb_lt d1 q QRat.zero
  have hnn : ∀ q : QRat, QRat.nonneg q ↔ QPair.nonneg d1 (QPair.emb q) := fun q =>
    ⟨fun h => QPair.nonneg_emb_of_nonneg d1 h, fun h =>
      match h with
      | Or.inl hp => natLe_of_lt ((QPair.pos_emb_iff d1 q).mp hp)
      | Or.inr h0 => QRat.nonneg_congr (QRat.eq_symm h0.1) (natLe_refl 0)⟩
  have hsq : ∀ q : QRat, QPair.eq (QPair.emb (QRat.mul q q)) (QPair.mul d1 (QPair.emb q) (QPair.emb q)) :=
    fun q => QPair.emb_mul d1 q q
  have hdsq : ∀ q : QRat, QPair.eq (QPair.emb (QRat.mul (QRat.ofNat d2) (QRat.mul q q)))
      (QPair.mul d1 D2 (QPair.mul d1 (QPair.emb q) (QPair.emb q))) := fun q =>
    QPair.eq_trans (QPair.emb_mul d1 (QRat.ofNat d2) (QRat.mul q q))
      (QPair.mul_congr d1 (QPair.eq_refl D2) (hsq q))
  constructor
  · intro h
    match h with
    | Or.inl ⟨ha, hb, hab⟩ =>
      exact Or.inl ⟨(hnn w.a).mp ha, (hnn w.b).mp hb,
        match hab with
        | Or.inl hpa => Or.inl ((QPair.pos_emb_iff d1 w.a).mpr hpa)
        | Or.inr hpb => Or.inr ((QPair.pos_emb_iff d1 w.b).mpr hpb)⟩
    | Or.inr (Or.inl ⟨ha, hb, hdom⟩) =>
      exact Or.inr (Or.inl ⟨(QPair.pos_emb_iff d1 w.a).mpr ha, (hlt0 w.b).mp hb,
        QPair.lt_congr d1 (hdsq w.b) (hsq w.a) ((QPair.emb_lt d1 _ _).mp hdom)⟩)
    | Or.inr (Or.inr ⟨ha, hb, hdom⟩) =>
      exact Or.inr (Or.inr ⟨(hlt0 w.a).mp ha, (QPair.pos_emb_iff d1 w.b).mpr hb,
        QPair.lt_congr d1 (hsq w.a) (hdsq w.b) ((QPair.emb_lt d1 _ _).mp hdom)⟩)
  · intro h
    match h with
    | Or.inl ⟨hu, hv, huv⟩ =>
      exact Or.inl ⟨(hnn w.a).mpr hu, (hnn w.b).mpr hv,
        match huv with
        | Or.inl hpu => Or.inl ((QPair.pos_emb_iff d1 w.a).mp hpu)
        | Or.inr hpv => Or.inr ((QPair.pos_emb_iff d1 w.b).mp hpv)⟩
    | Or.inr (Or.inl ⟨hu, hv, hdom⟩) =>
      exact Or.inr (Or.inl ⟨(QPair.pos_emb_iff d1 w.a).mp hu, (hlt0 w.b).mpr hv,
        (QPair.emb_lt d1 _ _).mpr (QPair.lt_congr d1 (QPair.eq_symm (hdsq w.b)) (QPair.eq_symm (hsq w.a)) hdom)⟩)
    | Or.inr (Or.inr ⟨hu, hv, hdom⟩) =>
      exact Or.inr (Or.inr ⟨(hlt0 w.a).mpr hu, (QPair.pos_emb_iff d1 w.b).mp hv,
        (QPair.emb_lt d1 _ _).mpr (QPair.lt_congr d1 (QPair.eq_symm (hsq w.a)) (QPair.eq_symm (hdsq w.b)) hdom)⟩)

theorem emb2_lt (d1 d2 : Nat) (w1 w2 : QPair) : QPair.lt d2 w1 w2 ↔ lt d1 d2 (emb2 w1) (emb2 w2) := by
  have heq : eq (emb2 (QPair.sub w2 w1)) (sub (emb2 w2) (emb2 w1)) :=
    ⟨QPair.emb_add w2.a (QRat.neg w1.a), QPair.emb_add w2.b (QRat.neg w1.b)⟩
  exact ⟨fun h => pos_congr d1 d2 heq ((emb2_pos_iff d1 d2 (QPair.sub w2 w1)).mp h),
         fun h => (emb2_pos_iff d1 d2 (QPair.sub w2 w1)).mpr (pos_congr d1 d2 (eq_symm heq) h)⟩

theorem pos_scale {d1 : Nat} (hd1 : NoRatSqrt d1) (d2 : Nat) {q : QPair} (hq : QPair.Pos d1 q)
    {y : QQuad} (hy : Pos d1 d2 y) : Pos d1 d2 (mul d1 d2 (emb1 q) y) := by
  let D2 := QPair.emb (QRat.ofNat d2)
  have heq : eq (mul d1 d2 (emb1 q) y) ⟨QPair.mul d1 q y.u, QPair.mul d1 q y.v⟩ :=
    ⟨QPair.eq_trans (QPair.add_congr (QPair.eq_refl _)
        (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.zero_mul d1 y.v)) (QPair.mul_zero d1 D2)))
        (QPair.add_zero _),
     QPair.eq_trans (QPair.add_congr (QPair.eq_refl _) (QPair.zero_mul d1 y.u)) (QPair.add_zero _)⟩
  have hq2 := QPair.mul_pos hd1 hq hq
  refine pos_congr d1 d2 (eq_symm heq) ?_
  match hy with
  | Or.inl ⟨hu, hv, huv⟩ =>
    exact Or.inl ⟨QPair.mul_nonneg hd1 (Or.inl hq) hu, QPair.mul_nonneg hd1 (Or.inl hq) hv,
      match huv with
      | Or.inl hpu => Or.inl (QPair.mul_pos hd1 hq hpu)
      | Or.inr hpv => Or.inr (QPair.mul_pos hd1 hq hpv)⟩
  | Or.inr (Or.inl ⟨hu, hv, hdom⟩) =>
    have hvlt : QPair.lt d1 (QPair.mul d1 q y.v) QPair.zero :=
      QPair.lt_congr d1 (QPair.eq_refl _) (QPair.mul_zero d1 q) (QPair.mul_lt_mul_of_pos_left hd1 hq hv)
    have hdom' := QPair.lt_congr d1
      (QPair.eq_trans (QPair.mul_left_comm d1 (QPair.mul d1 q q) D2 (QPair.mul d1 y.v y.v))
        (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.eq_symm (QPair.mul_mul_mul_comm d1 q y.v q y.v))))
      (QPair.eq_symm (QPair.mul_mul_mul_comm d1 q y.u q y.u))
      (QPair.mul_lt_mul_of_pos_left hd1 hq2 hdom)
    exact Or.inr (Or.inl ⟨QPair.mul_pos hd1 hq hu, hvlt, hdom'⟩)
  | Or.inr (Or.inr ⟨hu, hv, hdom⟩) =>
    have hult : QPair.lt d1 (QPair.mul d1 q y.u) QPair.zero :=
      QPair.lt_congr d1 (QPair.eq_refl _) (QPair.mul_zero d1 q) (QPair.mul_lt_mul_of_pos_left hd1 hq hu)
    have hdom' := QPair.lt_congr d1
      (QPair.eq_symm (QPair.mul_mul_mul_comm d1 q y.u q y.u))
      (QPair.eq_trans (QPair.mul_left_comm d1 (QPair.mul d1 q q) D2 (QPair.mul d1 y.v y.v))
        (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.eq_symm (QPair.mul_mul_mul_comm d1 q y.v q y.v))))
      (QPair.mul_lt_mul_of_pos_left hd1 hq2 hdom)
    exact Or.inr (Or.inr ⟨hult, QPair.mul_pos hd1 hq hv, hdom'⟩)

theorem pos_s2_mul {d1 d2 : Nat} (hi : IndepPair d1 d2) {y : QQuad} (hy : Pos d1 d2 y) :
    Pos d1 d2 (mul d1 d2 s2 y) := by
  let D2 := QPair.emb (QRat.ofNat d2)
  have hD2 : QPair.Pos d1 D2 := (QPair.pos_emb_iff d1 _).mpr ((QRat.ofNat_pos_iff d2).mpr (noRatSqrt_pos hi.hd2))
  have heq : eq (mul d1 d2 s2 y) ⟨QPair.mul d1 D2 y.v, y.u⟩ :=
    ⟨QPair.eq_trans (QPair.add_congr (QPair.zero_mul d1 y.u)
        (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.one_mul d1 y.v))) (QPair.zero_add _),
     QPair.eq_trans (QPair.add_congr (QPair.zero_mul d1 y.v) (QPair.one_mul d1 y.u)) (QPair.zero_add _)⟩
  refine pos_congr d1 d2 (eq_symm heq) ?_
  match hy with
  | Or.inl ⟨hu, hv, huv⟩ =>
    exact Or.inl ⟨QPair.mul_nonneg hi.hd1 (Or.inl hD2) hv, hu,
      match huv with
      | Or.inl hpu => Or.inr hpu
      | Or.inr hpv => Or.inl (QPair.mul_pos hi.hd1 hD2 hpv)⟩
  | Or.inr (Or.inl ⟨hu, hv, hdom⟩) =>
    have hult : QPair.lt d1 (QPair.mul d1 D2 y.v) QPair.zero :=
      QPair.lt_congr d1 (QPair.eq_refl _) (QPair.mul_zero d1 D2) (QPair.mul_lt_mul_of_pos_left hi.hd1 hD2 hv)
    have hdom' := QPair.lt_congr d1
      (QPair.eq_symm (QPair.eq_trans (QPair.mul_mul_mul_comm d1 D2 y.v D2 y.v)
        (QPair.mul_assoc d1 D2 D2 (QPair.mul d1 y.v y.v))))
      (QPair.eq_refl _) (QPair.mul_lt_mul_of_pos_left hi.hd1 hD2 hdom)
    exact Or.inr (Or.inr ⟨hult, hu, hdom'⟩)
  | Or.inr (Or.inr ⟨hu, hv, hdom⟩) =>
    have hdom' := QPair.lt_congr d1 (QPair.eq_refl _)
      (QPair.eq_symm (QPair.eq_trans (QPair.mul_mul_mul_comm d1 D2 y.v D2 y.v)
        (QPair.mul_assoc d1 D2 D2 (QPair.mul d1 y.v y.v))))
      (QPair.mul_lt_mul_of_pos_left hi.hd1 hD2 hdom)
    exact Or.inr (Or.inl ⟨QPair.mul_pos hi.hd1 hD2 hv, hu, hdom'⟩)

theorem decomp_quad (d1 d2 : Nat) (z : QQuad) : eq z (add (emb1 z.u) (mul d1 d2 (emb1 z.v) s2)) :=
  ⟨QPair.eq_symm (QPair.eq_trans
      (QPair.add_congr (QPair.eq_refl z.u)
        (QPair.eq_trans
          (QPair.add_congr (QPair.mul_zero d1 z.v)
            (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.zero_mul d1 QPair.one))
              (QPair.mul_zero d1 _)))
          (QPair.add_zero QPair.zero)))
      (QPair.add_zero z.u)),
   QPair.eq_symm (QPair.eq_trans
      (QPair.add_congr (QPair.eq_refl QPair.zero)
        (QPair.eq_trans (QPair.add_congr (QPair.mul_one d1 z.v) (QPair.zero_mul d1 QPair.zero))
          (QPair.add_zero z.v)))
      (QPair.zero_add z.v))⟩

theorem mul_pos_nonneg_left {d1 d2 : Nat} (hi : IndepPair d1 d2) {x y : QQuad}
    (hxu : QPair.nonneg d1 x.u) (hxv : QPair.nonneg d1 x.v)
    (hxuv : QPair.Pos d1 x.u ∨ QPair.Pos d1 x.v) (hy : Pos d1 d2 y) :
    Pos d1 d2 (mul d1 d2 x y) := by
  have heq : eq (mul d1 d2 x y) (add (mul d1 d2 (emb1 x.u) y) (mul d1 d2 (emb1 x.v) (mul d1 d2 s2 y))) :=
    eq_trans (mul_congr d1 d2 (decomp_quad d1 d2 x) (eq_refl y))
      (eq_trans (add_mul d1 d2 (emb1 x.u) (mul d1 d2 (emb1 x.v) s2) y)
        (add_congr (eq_refl (mul d1 d2 (emb1 x.u) y)) (mul_assoc d1 d2 (emb1 x.v) s2 y)))
  refine pos_congr d1 d2 (eq_symm heq) ?_
  match hxu, hxv with
  | Or.inl hpu, Or.inl hpv =>
    exact pos_add hi.hd1 d2 (pos_scale hi.hd1 d2 hpu hy)
      (pos_scale hi.hd1 d2 hpv (pos_s2_mul hi hy))
  | Or.inl hpu, Or.inr hv0 =>
    have hveq : eq (emb1 x.v) zero := ⟨hv0, QPair.eq_refl QPair.zero⟩
    have h0 : eq (mul d1 d2 (emb1 x.v) (mul d1 d2 s2 y)) zero :=
      eq_trans (mul_congr d1 d2 hveq (eq_refl (mul d1 d2 s2 y))) (zero_mul d1 d2 _)
    exact pos_congr d1 d2 (eq_symm (eq_trans (add_congr (eq_refl (mul d1 d2 (emb1 x.u) y)) h0) (add_zero _)))
      (pos_scale hi.hd1 d2 hpu hy)
  | Or.inr hu0, Or.inl hpv =>
    have hueq : eq (emb1 x.u) zero := ⟨hu0, QPair.eq_refl QPair.zero⟩
    have h0 : eq (mul d1 d2 (emb1 x.u) y) zero :=
      eq_trans (mul_congr d1 d2 hueq (eq_refl y)) (zero_mul d1 d2 y)
    exact pos_congr d1 d2 (eq_symm (eq_trans (add_congr h0 (eq_refl (mul d1 d2 (emb1 x.v) (mul d1 d2 s2 y)))) (zero_add _)))
      (pos_scale hi.hd1 d2 hpv (pos_s2_mul hi hy))
  | Or.inr hu0, Or.inr hv0 =>
    match hxuv with
    | Or.inl hpu => exact False.elim (QPair.pos_not_zero d1 x.u hpu hu0)
    | Or.inr hpv => exact False.elim (QPair.pos_not_zero d1 x.v hpv hv0)

theorem mul_pos {d1 d2 : Nat} (hi : IndepPair d1 d2) {x y : QQuad}
    (hx : Pos d1 d2 x) (hy : Pos d1 d2 y) : Pos d1 d2 (mul d1 d2 x y) := by
  let D2 := QPair.emb (QRat.ofNat d2)
  match hx with
  | Or.inl ⟨hxu, hxv, hxuv⟩ => exact mul_pos_nonneg_left hi hxu hxv hxuv hy
  | Or.inr (Or.inl ⟨hxu, hxv, hxdom⟩) =>
    have hnv : QPair.Pos d1 (QPair.neg x.v) := (QPair.neg_pos_iff d1 x.v).mpr hxv
    have hxc : eq (mul d1 d2 x (conj2 x)) (emb1 (norm2 d1 d2 x)) :=
      ⟨QPair.add_congr (QPair.eq_refl (QPair.mul d1 x.u x.u))
          (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.mul_neg_right d1 x.v x.v))
            (QPair.mul_neg_right d1 D2 (QPair.mul d1 x.v x.v))),
       QPair.eq_trans (QPair.add_congr (QPair.mul_neg_right d1 x.u x.v) (QPair.mul_comm d1 x.v x.u))
          (QPair.neg_add_self (QPair.mul d1 x.u x.v))⟩
    have hprod_pos : Pos d1 d2 (mul d1 d2 (conj2 x) (mul d1 d2 x y)) := by
      have heq : eq (mul d1 d2 (conj2 x) (mul d1 d2 x y)) (mul d1 d2 (emb1 (norm2 d1 d2 x)) y) :=
        eq_trans (eq_symm (mul_assoc d1 d2 (conj2 x) x y))
          (mul_congr d1 d2 (eq_trans (mul_comm d1 d2 (conj2 x) x) hxc) (eq_refl y))
      exact pos_congr d1 d2 (eq_symm heq) (pos_scale hi.hd1 d2 hxdom hy)
    match pos_trichotomy hi (mul d1 d2 x y) with
    | Or.inl hp => exact hp
    | Or.inr (Or.inl h0) =>
      exact False.elim (pos_not_zero d1 d2 (mul d1 d2 (conj2 x) (mul d1 d2 x y)) hprod_pos
        (eq_trans (mul_congr d1 d2 (eq_refl (conj2 x)) h0) (mul_zero d1 d2 (conj2 x))))
    | Or.inr (Or.inr hn) =>
      have hneg_pos := mul_pos_nonneg_left hi (x := conj2 x) (Or.inl hxu) (Or.inl hnv) (Or.inl hxu) hn
      exact False.elim (pos_neg_false hi.hd1 d2 hprod_pos
        (pos_congr d1 d2 (mul_neg_right d1 d2 (conj2 x) (mul d1 d2 x y)) hneg_pos))
  | Or.inr (Or.inr ⟨hxu, hxv, hxdom⟩) =>
    let w : QQuad := neg (conj2 x)
    have hnu : QPair.Pos d1 (QPair.neg x.u) := (QPair.neg_pos_iff d1 x.u).mpr hxu
    have hxw : eq (mul d1 d2 x w) (emb1 (QPair.sub (QPair.mul d1 D2 (QPair.mul d1 x.v x.v)) (QPair.mul d1 x.u x.u))) :=
      ⟨QPair.eq_trans (QPair.add_comm _ _) (QPair.add_congr (QPair.eq_refl _) (QPair.mul_neg_right d1 x.u x.u)),
       QPair.eq_trans (QPair.add_congr (QPair.eq_refl (QPair.mul d1 x.u x.v))
          (QPair.eq_trans (QPair.mul_neg_right d1 x.v x.u) (QPair.neg_congr (QPair.mul_comm d1 x.v x.u))))
         (QPair.add_neg_self (QPair.mul d1 x.u x.v))⟩
    have hprod_pos : Pos d1 d2 (mul d1 d2 w (mul d1 d2 x y)) := by
      have heq : eq (mul d1 d2 w (mul d1 d2 x y))
          (mul d1 d2 (emb1 (QPair.sub (QPair.mul d1 D2 (QPair.mul d1 x.v x.v)) (QPair.mul d1 x.u x.u))) y) :=
        eq_trans (eq_symm (mul_assoc d1 d2 w x y))
          (mul_congr d1 d2 (eq_trans (mul_comm d1 d2 w x) hxw) (eq_refl y))
      exact pos_congr d1 d2 (eq_symm heq) (pos_scale hi.hd1 d2 hxdom hy)
    match pos_trichotomy hi (mul d1 d2 x y) with
    | Or.inl hp => exact hp
    | Or.inr (Or.inl h0) =>
      exact False.elim (pos_not_zero d1 d2 (mul d1 d2 w (mul d1 d2 x y)) hprod_pos
        (eq_trans (mul_congr d1 d2 (eq_refl w) h0) (mul_zero d1 d2 w)))
    | Or.inr (Or.inr hn) =>
      have hneg_pos := mul_pos_nonneg_left hi (x := w) (Or.inl hnu) (Or.inl hxv) (Or.inl hnu) hn
      exact False.elim (pos_neg_false hi.hd1 d2 hprod_pos
        (pos_congr d1 d2 (mul_neg_right d1 d2 w (mul d1 d2 x y)) hneg_pos))

/-! ## Section 5: Exact N4 Bool decision procedure for QQuad order (zero floats, zero axioms) -/

def posBool (d1 d2 : Nat) (x : QQuad) : Bool :=
  let D2 := QPair.emb (QRat.ofNat d2)
  match QPair.posBool d1 x.u with
  | true =>
    match QPair.ltBool d1 x.v QPair.zero with
    | true => QPair.ltBool d1 (QPair.mul d1 D2 (QPair.mul d1 x.v x.v)) (QPair.mul d1 x.u x.u)
    | false => true
  | false =>
    match QPair.ltBool d1 x.u QPair.zero with
    | true =>
      match QPair.posBool d1 x.v with
      | true => QPair.ltBool d1 (QPair.mul d1 x.u x.u) (QPair.mul d1 D2 (QPair.mul d1 x.v x.v))
      | false => false
    | false => QPair.posBool d1 x.v

def ltBool (d1 d2 : Nat) (x y : QQuad) : Bool := posBool d1 d2 (sub y x)

theorem posBool_true_iff {d1 : Nat} (hd1 : NoRatSqrt d1) (d2 : Nat) (x : QQuad) :
    posBool d1 d2 x = true ↔ Pos d1 d2 x := by
  let D2 := QPair.emb (QRat.ofNat d2)
  unfold posBool
  match hu_pos : QPair.posBool d1 x.u with
  | true =>
    have hpu : QPair.Pos d1 x.u := (QPair.posBool_true_iff d1 x.u).mp hu_pos
    match hv_neg : QPair.ltBool d1 x.v QPair.zero with
    | true =>
      have hvlt : QPair.lt d1 x.v QPair.zero := (QPair.ltBool_true_iff d1 _ _).mp hv_neg
      constructor
      · intro hdom
        exact Or.inr (Or.inl ⟨hpu, hvlt, (QPair.ltBool_true_iff d1 _ _).mp hdom⟩)
      · intro hp
        match hp with
        | Or.inl ⟨_, hvn, _⟩ =>
          exact False.elim (QPair.not_le_of_lt hd1 hvlt ((QPair.nonneg_iff_zero_le d1 x.v).mp hvn))
        | Or.inr (Or.inl ⟨_, _, hdom⟩) => exact (QPair.ltBool_true_iff d1 _ _).mpr hdom
        | Or.inr (Or.inr ⟨hult, _, _⟩) =>
          exact False.elim (QPair.lt_irrefl d1 QPair.zero
            (QPair.lt_trans hd1 ((QPair.pos_iff_zero_lt d1 x.u).mp hpu) hult))
    | false =>
      have hvn : QPair.nonneg d1 x.v :=
        (QPair.nonneg_iff_zero_le d1 x.v).mpr ((QPair.ltBool_false_iff hd1 _ _).mp hv_neg)
      exact ⟨fun _ => Or.inl ⟨Or.inl hpu, hvn, Or.inl hpu⟩, fun _ => rfl⟩
  | false =>
    have hu_not_pos : ¬ QPair.Pos d1 x.u := fun hp =>
      Bool.noConfusion (Eq.trans hu_pos.symm ((QPair.posBool_true_iff d1 x.u).mpr hp))
    match hu_neg : QPair.ltBool d1 x.u QPair.zero with
    | true =>
      have hult : QPair.lt d1 x.u QPair.zero := (QPair.ltBool_true_iff d1 _ _).mp hu_neg
      match hv_pos : QPair.posBool d1 x.v with
      | true =>
        have hpv : QPair.Pos d1 x.v := (QPair.posBool_true_iff d1 x.v).mp hv_pos
        constructor
        · intro hdom
          exact Or.inr (Or.inr ⟨hult, hpv, (QPair.ltBool_true_iff d1 _ _).mp hdom⟩)
        · intro hp
          match hp with
          | Or.inl ⟨hun, _, _⟩ =>
            exact False.elim (QPair.not_le_of_lt hd1 hult ((QPair.nonneg_iff_zero_le d1 x.u).mp hun))
          | Or.inr (Or.inl ⟨hpu, _, _⟩) => exact False.elim (hu_not_pos hpu)
          | Or.inr (Or.inr ⟨_, _, hdom⟩) => exact (QPair.ltBool_true_iff d1 _ _).mpr hdom
      | false =>
        have hv_not_pos : ¬ QPair.Pos d1 x.v := fun hp =>
          Bool.noConfusion (Eq.trans hv_pos.symm ((QPair.posBool_true_iff d1 x.v).mpr hp))
        constructor
        · intro hf; exact Bool.noConfusion hf
        · intro hp
          match hp with
          | Or.inl ⟨hun, _, _⟩ =>
            exact False.elim (QPair.not_le_of_lt hd1 hult ((QPair.nonneg_iff_zero_le d1 x.u).mp hun))
          | Or.inr (Or.inl ⟨hpu, _, _⟩) => exact False.elim (hu_not_pos hpu)
          | Or.inr (Or.inr ⟨_, hpv, _⟩) => exact False.elim (hv_not_pos hpv)
    | false =>
      have hu_ge : QPair.le d1 QPair.zero x.u := (QPair.ltBool_false_iff hd1 _ _).mp hu_neg
      have hu_nn : QPair.nonneg d1 x.u := (QPair.nonneg_iff_zero_le d1 x.u).mpr hu_ge
      constructor
      · intro hv
        have hpv : QPair.Pos d1 x.v := (QPair.posBool_true_iff d1 x.v).mp hv
        exact Or.inl ⟨hu_nn, Or.inl hpv, Or.inr hpv⟩
      · intro hp
        match hp with
        | Or.inl ⟨_, _, Or.inl hpu⟩ => exact False.elim (hu_not_pos hpu)
        | Or.inl ⟨_, _, Or.inr hpv⟩ => exact (QPair.posBool_true_iff d1 x.v).mpr hpv
        | Or.inr (Or.inl ⟨hpu, _, _⟩) => exact False.elim (hu_not_pos hpu)
        | Or.inr (Or.inr ⟨hult, _, _⟩) => exact False.elim (QPair.not_le_of_lt hd1 hult hu_ge)

theorem ltBool_true_iff {d1 : Nat} (hd1 : NoRatSqrt d1) (d2 : Nat) (x y : QQuad) :
    ltBool d1 d2 x y = true ↔ lt d1 d2 x y :=
  posBool_true_iff hd1 d2 (sub y x)

theorem ltBool_false_iff {d1 d2 : Nat} (hi : IndepPair d1 d2) (x y : QQuad) :
    ltBool d1 d2 x y = false ↔ le d1 d2 y x := by
  constructor
  · intro h
    match trichotomy hi x y with
    | Or.inl hlt =>
      have ht := (ltBool_true_iff hi.hd1 d2 x y).mpr hlt
      rw [h] at ht
      exact Bool.noConfusion ht
    | Or.inr (Or.inl heq) => exact Or.inr (eq_symm heq)
    | Or.inr (Or.inr hgt) => exact Or.inl hgt
  · intro hle
    match h : ltBool d1 d2 x y with
    | false => rfl
    | true =>
      have hlt := (ltBool_true_iff hi.hd1 d2 x y).mp h
      match hle with
      | Or.inl hyx => exact False.elim (lt_irrefl d1 d2 x (lt_trans hi.hd1 d2 hlt hyx))
      | Or.inr heq => exact False.elim (lt_irrefl d1 d2 y (lt_congr d1 d2 (eq_symm heq) (eq_refl y) hlt))

/-! ## Section 6: Constructive density over QPair (d1), QRat, and QPair (d2) -/

theorem bisect_width_lt_qpair {d1 d2 : Nat} (hi : IndepPair d1 d2) (eps : QPair)
    (heps : QPair.Pos d1 eps) :
    ∃ n : Nat, QPair.lt d1 (QPair.emb (QRat.sub (QPair.bisect d2 n).2 (QPair.bisect d2 n).1)) eps := by
  let ⟨n, hn⟩ := QPair.archimedean hi.hd1 (QPair.emb (QRat.sub (QRat.ofNat d2) QRat.one)) eps heps
  refine ⟨n, ?_⟩
  have hw := (QPair.bisect_invariants hi.hd2 n).2.2.2.2
  have hw' : QPair.eq
      (QPair.mul d1 (QPair.emb (QRat.sub (QPair.bisect d2 n).2 (QPair.bisect d2 n).1))
                    (QPair.emb (QRat.ofNat (pow2 n))))
      (QPair.emb (QRat.sub (QRat.ofNat d2) QRat.one)) :=
    QPair.eq_trans (QPair.eq_symm (QPair.emb_mul d1 _ _))
      ⟨QRat.eq_trans (QRat.mul_comm _ _) hw, QRat.eq_refl QRat.zero⟩
  have h1 := QPair.lt_congr d1 (QPair.eq_symm hw') (QPair.eq_refl _) hn
  have hpow_pos : QPair.Pos d1 (QPair.emb (QRat.ofNat (pow2 n))) :=
    (QPair.pos_emb_iff d1 _).mpr ((QRat.ofNat_pos_iff _).mpr (pow2_pos n))
  exact (QPair.mul_lt_mul_of_pos_right_iff hi.hd1 hpow_pos).mp h1

theorem approx_sandwich {d1 d2 : Nat} (hi : IndepPair d1 d2) (v eps : QPair)
    (heps : QPair.Pos d1 eps) :
    ∃ t : QPair, Pos d1 d2 ⟨t, QPair.neg v⟩ ∧ Pos d1 d2 ⟨QPair.sub eps t, v⟩ := by
  let D2 := QPair.emb (QRat.ofNat d2)
  match QPair.pos_trichotomy hi.hd1 v with
  | Or.inr (Or.inl hv0) =>
    refine ⟨QPair.half eps, ?_, ?_⟩
    · have hhp := QPair.half_pos d1 heps
      exact Or.inl ⟨Or.inl hhp, Or.inr (QPair.neg_congr hv0), Or.inl hhp⟩
    · have hsub : QPair.eq (QPair.sub eps (QPair.half eps)) (QPair.half eps) :=
        QPair.eq_trans (QPair.sub_congr (QPair.eq_symm (QPair.half_add_half eps)) (QPair.eq_refl _))
          (QPair.add_sub_cancel (QPair.half eps) (QPair.half eps))
      have hhp := QPair.pos_congr d1 (QPair.eq_symm hsub) (QPair.half_pos d1 heps)
      exact Or.inl ⟨Or.inl hhp, Or.inr hv0, Or.inl hhp⟩
  | Or.inl hpv =>
    have hvne : ¬ QPair.eq v QPair.zero := QPair.pos_not_zero d1 v hpv
    let delta := QPair.mul d1 eps (QPair.inv d1 v)
    have hdelta := QPair.mul_pos hi.hd1 heps (QPair.inv_pos hi.hd1 hpv)
    let ⟨n, hn⟩ := bisect_width_lt_qpair hi delta hdelta
    let lo := QPair.emb (QPair.bisect d2 n).1
    let hi_b := QPair.emb (QPair.bisect d2 n).2
    have hinv := QPair.bisect_invariants hi.hd2 n
    have hlo_pos : QPair.Pos d1 lo := (QPair.pos_emb_iff d1 _).mpr hinv.1
    have hhi_pos : QPair.Pos d1 hi_b := (QPair.pos_emb_iff d1 _).mpr hinv.2.1
    have hlo2 : QPair.lt d1 (QPair.mul d1 lo lo) D2 :=
      QPair.lt_congr d1 (QPair.emb_mul d1 _ _) (QPair.eq_refl D2) ((QPair.emb_lt d1 _ _).mp hinv.2.2.1)
    have hhi2 : QPair.lt d1 D2 (QPair.mul d1 hi_b hi_b) :=
      QPair.lt_congr d1 (QPair.eq_refl D2) (QPair.emb_mul d1 _ _) ((QPair.emb_lt d1 _ _).mp hinv.2.2.2.1)
    let t := QPair.mul d1 v hi_b
    refine ⟨t, ?_, ?_⟩
    · have ht_pos := QPair.mul_pos hi.hd1 hpv hhi_pos
      have hnv_lt : QPair.lt d1 (QPair.neg v) QPair.zero :=
        (QPair.neg_lt_neg_iff d1 QPair.zero v).mpr ((QPair.pos_iff_zero_lt d1 v).mp hpv)
      have hdom : QPair.lt d1 (QPair.mul d1 D2 (QPair.mul d1 (QPair.neg v) (QPair.neg v))) (QPair.mul d1 t t) := by
        have s := QPair.mul_lt_mul_of_pos_right hi.hd1 (QPair.mul_pos hi.hd1 hpv hpv) hhi2
        have eL := QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.eq_symm (QPair.neg_mul_neg d1 v v))
        have eR := QPair.eq_trans (QPair.mul_comm d1 (QPair.mul d1 hi_b hi_b) (QPair.mul d1 v v))
          (QPair.eq_symm (QPair.mul_mul_mul_comm d1 v hi_b v hi_b))
        exact QPair.lt_congr d1 eL eR s
      exact Or.inr (Or.inl ⟨ht_pos, hnv_lt, hdom⟩)
    · have hsub_eq : QPair.eq (QPair.emb (QRat.sub (QPair.bisect d2 n).2 (QPair.bisect d2 n).1))
                              (QPair.sub hi_b lo) :=
        QPair.emb_add (QPair.bisect d2 n).2 (QRat.neg (QPair.bisect d2 n).1)
      have hvw : QPair.lt d1 (QPair.mul d1 v (QPair.sub hi_b lo)) eps := by
        have s := QPair.mul_lt_mul_of_pos_left hi.hd1 hpv (QPair.lt_congr d1 hsub_eq (QPair.eq_refl delta) hn)
        have eR : QPair.eq (QPair.mul d1 v delta) eps :=
          QPair.eq_trans (QPair.mul_left_comm d1 v eps (QPair.inv d1 v))
            (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl eps) (QPair.mul_inv_cancel hi.hd1 hvne))
              (QPair.mul_one d1 eps))
        exact QPair.lt_congr d1 (QPair.eq_refl _) eR s
      have hm1 : Pos d1 d2 ⟨QPair.sub eps (QPair.mul d1 v (QPair.sub hi_b lo)), QPair.zero⟩ :=
        Or.inl ⟨Or.inl hvw, QPair.nonneg_zero d1, Or.inl hvw⟩
      have hm2 : Pos d1 d2 ⟨QPair.neg (QPair.mul d1 v lo), v⟩ := by
        have hlt : QPair.lt d1 (QPair.neg (QPair.mul d1 v lo)) QPair.zero :=
          (QPair.neg_lt_neg_iff d1 QPair.zero _).mpr ((QPair.pos_iff_zero_lt d1 _).mp (QPair.mul_pos hi.hd1 hpv hlo_pos))
        have hdom : QPair.lt d1 (QPair.mul d1 (QPair.neg (QPair.mul d1 v lo)) (QPair.neg (QPair.mul d1 v lo)))
                                (QPair.mul d1 D2 (QPair.mul d1 v v)) := by
          have s := QPair.mul_lt_mul_of_pos_right hi.hd1 (QPair.mul_pos hi.hd1 hpv hpv) hlo2
          have eL := QPair.eq_trans (QPair.mul_comm d1 (QPair.mul d1 lo lo) (QPair.mul d1 v v))
            (QPair.eq_trans (QPair.eq_symm (QPair.mul_mul_mul_comm d1 v lo v lo))
              (QPair.eq_symm (QPair.neg_mul_neg d1 (QPair.mul d1 v lo) (QPair.mul d1 v lo))))
          exact QPair.lt_congr d1 eL (QPair.eq_refl _) s
        exact Or.inr (Or.inr ⟨hlt, hpv, hdom⟩)
      have heq : eq (add ⟨QPair.sub eps (QPair.mul d1 v (QPair.sub hi_b lo)), QPair.zero⟩
                         ⟨QPair.neg (QPair.mul d1 v lo), v⟩)
                    ⟨QPair.sub eps t, v⟩ := by
        constructor
        · have s1 := QPair.add_assoc eps (QPair.neg (QPair.mul d1 v (QPair.sub hi_b lo))) (QPair.neg (QPair.mul d1 v lo))
          have s2 : QPair.eq (QPair.add (QPair.neg (QPair.mul d1 v (QPair.sub hi_b lo))) (QPair.neg (QPair.mul d1 v lo)))
                             (QPair.neg t) :=
            QPair.eq_trans (QPair.eq_symm (QPair.neg_add _ _))
              (QPair.neg_congr (QPair.eq_trans (QPair.eq_symm (QPair.mul_add d1 v (QPair.sub hi_b lo) lo))
                (QPair.mul_congr d1 (QPair.eq_refl v) (QPair.sub_add_cancel hi_b lo))))
          exact QPair.eq_trans s1 (QPair.add_congr (QPair.eq_refl eps) s2)
        · exact QPair.zero_add v
      exact pos_congr d1 d2 heq (pos_add hi.hd1 d2 hm1 hm2)
  | Or.inr (Or.inr hnv) =>
    let nv := QPair.neg v
    have hvlt : QPair.lt d1 v QPair.zero := (QPair.neg_pos_iff d1 v).mp hnv
    have hnvne : ¬ QPair.eq nv QPair.zero := QPair.pos_not_zero d1 nv hnv
    let delta := QPair.mul d1 eps (QPair.inv d1 nv)
    have hdelta := QPair.mul_pos hi.hd1 heps (QPair.inv_pos hi.hd1 hnv)
    let ⟨n, hn⟩ := bisect_width_lt_qpair hi delta hdelta
    let lo := QPair.emb (QPair.bisect d2 n).1
    let hi_b := QPair.emb (QPair.bisect d2 n).2
    have hinv := QPair.bisect_invariants hi.hd2 n
    have hlo_pos : QPair.Pos d1 lo := (QPair.pos_emb_iff d1 _).mpr hinv.1
    have hhi_pos : QPair.Pos d1 hi_b := (QPair.pos_emb_iff d1 _).mpr hinv.2.1
    have hlo2 : QPair.lt d1 (QPair.mul d1 lo lo) D2 :=
      QPair.lt_congr d1 (QPair.emb_mul d1 _ _) (QPair.eq_refl D2) ((QPair.emb_lt d1 _ _).mp hinv.2.2.1)
    have hhi2 : QPair.lt d1 D2 (QPair.mul d1 hi_b hi_b) :=
      QPair.lt_congr d1 (QPair.eq_refl D2) (QPair.emb_mul d1 _ _) ((QPair.emb_lt d1 _ _).mp hinv.2.2.2.1)
    let t := QPair.neg (QPair.mul d1 nv lo)
    refine ⟨t, ?_, ?_⟩
    · have ht_lt : QPair.lt d1 t QPair.zero :=
        (QPair.neg_lt_neg_iff d1 QPair.zero _).mpr ((QPair.pos_iff_zero_lt d1 _).mp (QPair.mul_pos hi.hd1 hnv hlo_pos))
      have hdom : QPair.lt d1 (QPair.mul d1 t t) (QPair.mul d1 D2 (QPair.mul d1 nv nv)) := by
        have s := QPair.mul_lt_mul_of_pos_right hi.hd1 (QPair.mul_pos hi.hd1 hnv hnv) hlo2
        have eL := QPair.eq_trans (QPair.mul_comm d1 (QPair.mul d1 lo lo) (QPair.mul d1 nv nv))
          (QPair.eq_trans (QPair.eq_symm (QPair.mul_mul_mul_comm d1 nv lo nv lo))
            (QPair.eq_symm (QPair.neg_mul_neg d1 (QPair.mul d1 nv lo) (QPair.mul d1 nv lo))))
        exact QPair.lt_congr d1 eL (QPair.eq_refl _) s
      exact Or.inr (Or.inr ⟨ht_lt, hnv, hdom⟩)
    · have hsub_eq : QPair.eq (QPair.emb (QRat.sub (QPair.bisect d2 n).2 (QPair.bisect d2 n).1))
                              (QPair.sub hi_b lo) :=
        QPair.emb_add (QPair.bisect d2 n).2 (QRat.neg (QPair.bisect d2 n).1)
      have hvw : QPair.lt d1 (QPair.mul d1 nv (QPair.sub hi_b lo)) eps := by
        have s := QPair.mul_lt_mul_of_pos_left hi.hd1 hnv (QPair.lt_congr d1 hsub_eq (QPair.eq_refl delta) hn)
        have eR : QPair.eq (QPair.mul d1 nv delta) eps :=
          QPair.eq_trans (QPair.mul_left_comm d1 nv eps (QPair.inv d1 nv))
            (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl eps) (QPair.mul_inv_cancel hi.hd1 hnvne))
              (QPair.mul_one d1 eps))
        exact QPair.lt_congr d1 (QPair.eq_refl _) eR s
      have hm1 : Pos d1 d2 ⟨QPair.sub eps (QPair.mul d1 nv (QPair.sub hi_b lo)), QPair.zero⟩ :=
        Or.inl ⟨Or.inl hvw, QPair.nonneg_zero d1, Or.inl hvw⟩
      have hm2 : Pos d1 d2 ⟨QPair.mul d1 nv hi_b, v⟩ := by
        have hpos := QPair.mul_pos hi.hd1 hnv hhi_pos
        have hdom : QPair.lt d1 (QPair.mul d1 D2 (QPair.mul d1 v v))
                                (QPair.mul d1 (QPair.mul d1 nv hi_b) (QPair.mul d1 nv hi_b)) := by
          have s := QPair.mul_lt_mul_of_pos_right hi.hd1 (QPair.mul_pos hi.hd1 hnv hnv) hhi2
          have eL := QPair.mul_congr d1 (QPair.eq_refl D2) (QPair.neg_mul_neg d1 v v)
          have eR := QPair.eq_trans (QPair.mul_comm d1 (QPair.mul d1 hi_b hi_b) (QPair.mul d1 nv nv))
            (QPair.eq_symm (QPair.mul_mul_mul_comm d1 nv hi_b nv hi_b))
          exact QPair.lt_congr d1 eL eR s
        exact Or.inr (Or.inl ⟨hpos, hvlt, hdom⟩)
      have heq : eq (add ⟨QPair.sub eps (QPair.mul d1 nv (QPair.sub hi_b lo)), QPair.zero⟩
                         ⟨QPair.mul d1 nv hi_b, v⟩)
                    ⟨QPair.sub eps t, v⟩ := by
        constructor
        · have s1 := QPair.add_assoc eps (QPair.neg (QPair.mul d1 nv (QPair.sub hi_b lo))) (QPair.mul d1 nv hi_b)
          have s2 : QPair.eq (QPair.add (QPair.neg (QPair.mul d1 nv (QPair.sub hi_b lo))) (QPair.mul d1 nv hi_b))
                             (QPair.mul d1 nv lo) := by
            have e1 : QPair.eq (QPair.mul d1 nv hi_b)
                               (QPair.add (QPair.mul d1 nv (QPair.sub hi_b lo)) (QPair.mul d1 nv lo)) :=
              QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl nv) (QPair.eq_symm (QPair.sub_add_cancel hi_b lo)))
                (QPair.mul_add d1 nv (QPair.sub hi_b lo) lo)
            exact QPair.eq_trans (QPair.add_congr (QPair.eq_refl _) e1)
              (QPair.eq_trans (QPair.eq_symm (QPair.add_assoc _ _ _))
                (QPair.eq_trans (QPair.add_congr (QPair.neg_add_self _) (QPair.eq_refl _))
                  (QPair.zero_add _)))
          exact QPair.eq_trans s1 (QPair.add_congr (QPair.eq_refl eps) s2)
        · exact QPair.zero_add v
      exact pos_congr d1 d2 heq (pos_add hi.hd1 d2 hm1 hm2)

theorem pos_margin {d1 d2 : Nat} (hi : IndepPair d1 d2) (z : QQuad) (hz : Pos d1 d2 z) :
    ∃ eps : QPair, QPair.Pos d1 eps ∧ Pos d1 d2 ⟨QPair.sub z.u eps, z.v⟩ := by
  let D2 := QPair.emb (QRat.ofNat d2)
  have hD2 : QPair.Pos d1 D2 := (QPair.pos_emb_iff d1 _).mpr ((QRat.ofNat_pos_iff d2).mpr (noRatSqrt_pos hi.hd2))
  match hz with
  | Or.inl ⟨_, hv, Or.inl hpu⟩ =>
    refine ⟨QPair.half z.u, QPair.half_pos d1 hpu, ?_⟩
    have hsub : QPair.eq (QPair.sub z.u (QPair.half z.u)) (QPair.half z.u) :=
      QPair.eq_trans (QPair.sub_congr (QPair.eq_symm (QPair.half_add_half z.u)) (QPair.eq_refl _))
        (QPair.add_sub_cancel (QPair.half z.u) (QPair.half z.u))
    have hp := QPair.pos_congr d1 (QPair.eq_symm hsub) (QPair.half_pos d1 hpu)
    exact Or.inl ⟨Or.inl hp, hv, Or.inl hp⟩
  | Or.inl ⟨hu, _, Or.inr hpv⟩ =>
    refine ⟨z.v, hpv, ?_⟩
    have h1 : Pos d1 d2 ⟨QPair.neg z.v, z.v⟩ := by
      have hlt : QPair.lt d1 (QPair.neg z.v) QPair.zero :=
        (QPair.neg_lt_neg_iff d1 QPair.zero z.v).mpr ((QPair.pos_iff_zero_lt d1 z.v).mp hpv)
      have h1d : QPair.lt d1 QPair.one D2 :=
        (QPair.emb_lt d1 QRat.one (QRat.ofNat d2)).mp ((QRat.ofNat_lt_iff 1 d2).mpr (noRatSqrt_gt_one hi.hd2))
      have hdom : QPair.lt d1 (QPair.mul d1 (QPair.neg z.v) (QPair.neg z.v))
                              (QPair.mul d1 D2 (QPair.mul d1 z.v z.v)) :=
        QPair.lt_congr d1 (QPair.eq_trans (QPair.one_mul d1 _) (QPair.eq_symm (QPair.neg_mul_neg d1 z.v z.v)))
          (QPair.eq_refl _) (QPair.mul_lt_mul_of_pos_right hi.hd1 (QPair.mul_pos hi.hd1 hpv hpv) h1d)
      exact Or.inr (Or.inr ⟨hlt, hpv, hdom⟩)
    have h2 := pos_add_nonneg_left hi.hd1 d2 (x := ⟨z.u, QPair.zero⟩) hu (QPair.nonneg_zero d1) h1
    have heq : eq (add ⟨z.u, QPair.zero⟩ ⟨QPair.neg z.v, z.v⟩) ⟨QPair.sub z.u z.v, z.v⟩ :=
      ⟨QPair.eq_refl _, QPair.zero_add z.v⟩
    exact pos_congr d1 d2 heq h2
  | Or.inr (Or.inl ⟨hpu, hvlt, hdom⟩) =>
    let M := QPair.sub (QPair.mul d1 z.u z.u) (QPair.mul d1 D2 (QPair.mul d1 z.v z.v))
    have hM : QPair.Pos d1 M := hdom
    let twoU := QPair.mul d1 (QPair.emb (QRat.ofNat 2)) z.u
    have h2 : QPair.Pos d1 (QPair.emb (QRat.ofNat 2)) :=
      (QPair.pos_emb_iff d1 _).mpr ((QRat.ofNat_pos_iff 2).mpr (nat_zero_lt_succ 1))
    have h2u : QPair.Pos d1 twoU := QPair.mul_pos hi.hd1 h2 hpu
    have h2une : ¬ QPair.eq twoU QPair.zero := QPair.pos_not_zero d1 twoU h2u
    let eps := QPair.mul d1 M (QPair.inv d1 twoU)
    have heps : QPair.Pos d1 eps := QPair.mul_pos hi.hd1 hM (QPair.inv_pos hi.hd1 h2u)
    refine ⟨eps, heps, ?_⟩
    have hsub_eq : QPair.eq (QPair.mul d1 (QPair.sub z.u eps) twoU)
                            (QPair.add (QPair.mul d1 z.u z.u) (QPair.mul d1 D2 (QPair.mul d1 z.v z.v))) := by
      have s1 := QPair.sub_mul d1 z.u eps twoU
      have s2 := QPair.mul_congr d1 (QPair.eq_refl z.u) (QPair.mul_comm d1 (QPair.emb (QRat.ofNat 2)) z.u)
      have s3 := QPair.eq_trans (QPair.eq_symm (QPair.mul_assoc d1 z.u z.u (QPair.emb (QRat.ofNat 2))))
        (QPair.eq_trans (QPair.mul_comm d1 _ (QPair.emb (QRat.ofNat 2))) (QPair.two_mul d1 (QPair.mul d1 z.u z.u)))
      have s4 : QPair.eq (QPair.mul d1 eps twoU) M :=
        QPair.eq_trans (QPair.mul_assoc d1 M (QPair.inv d1 twoU) twoU)
          (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl M)
            (QPair.eq_trans (QPair.mul_comm d1 (QPair.inv d1 twoU) twoU) (QPair.mul_inv_cancel hi.hd1 h2une)))
            (QPair.mul_one d1 M))
      have s5 := QPair.eq_trans (QPair.add_congr (QPair.eq_trans s2 s3) (QPair.neg_congr s4))
        (QPair.eq_trans (QPair.add_congr (QPair.eq_refl _)
            (QPair.neg_sub (QPair.mul d1 z.u z.u) (QPair.mul d1 D2 (QPair.mul d1 z.v z.v))))
          (QPair.eq_trans (QPair.add_assoc (QPair.mul d1 z.u z.u) (QPair.mul d1 z.u z.u)
              (QPair.add (QPair.mul d1 D2 (QPair.mul d1 z.v z.v)) (QPair.neg (QPair.mul d1 z.u z.u))))
            (QPair.add_congr (QPair.eq_refl _)
              (QPair.eq_trans (QPair.add_left_comm (QPair.mul d1 z.u z.u)
                  (QPair.mul d1 D2 (QPair.mul d1 z.v z.v)) (QPair.neg (QPair.mul d1 z.u z.u)))
                (QPair.eq_trans (QPair.add_congr (QPair.eq_refl _) (QPair.add_neg_self _))
                  (QPair.add_zero _))))))
      exact QPair.eq_trans s1 s5
    have hsub_pos : QPair.Pos d1 (QPair.sub z.u eps) := by
      have hp := QPair.pos_congr d1 (QPair.eq_symm hsub_eq)
        (QPair.pos_add_nonneg hi.hd1 (QPair.mul_pos hi.hd1 hpu hpu)
          (QPair.mul_nonneg hi.hd1 (Or.inl hD2) (QPair.sq_nonneg hi.hd1 z.v)))
      have hlt : QPair.lt d1 (QPair.mul d1 QPair.zero twoU) (QPair.mul d1 (QPair.sub z.u eps) twoU) :=
        QPair.lt_congr d1 (QPair.eq_symm (QPair.zero_mul d1 twoU)) (QPair.eq_refl _)
          ((QPair.pos_iff_zero_lt d1 _).mp hp)
      exact (QPair.pos_iff_zero_lt d1 _).mpr ((QPair.mul_lt_mul_of_pos_right_iff hi.hd1 h2u).mp hlt)
    have hdom' : QPair.lt d1 (QPair.mul d1 D2 (QPair.mul d1 z.v z.v))
                             (QPair.mul d1 (QPair.sub z.u eps) (QPair.sub z.u eps)) := by
      have htwoU2 := QPair.mul_pos hi.hd1 h2u h2u
      let X := QPair.mul d1 z.u z.u
      let Y := QPair.mul d1 D2 (QPair.mul d1 z.v z.v)
      have hR : QPair.eq (QPair.mul d1 (QPair.mul d1 (QPair.sub z.u eps) (QPair.sub z.u eps)) (QPair.mul d1 twoU twoU))
                         (QPair.mul d1 (QPair.add X Y) (QPair.add X Y)) :=
        QPair.eq_trans (QPair.mul_mul_mul_comm d1 (QPair.sub z.u eps) (QPair.sub z.u eps) twoU twoU)
          (QPair.mul_congr d1 hsub_eq hsub_eq)
      have h4XY : QPair.eq (QPair.mul d1 Y (QPair.mul d1 twoU twoU))
                           (QPair.mul d1 (QPair.emb (QRat.ofNat 4)) (QPair.mul d1 X Y)) := by
        have s1 := QPair.mul_mul_mul_comm d1 (QPair.emb (QRat.ofNat 2)) z.u (QPair.emb (QRat.ofNat 2)) z.u
        have s2 : QPair.eq (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.emb (QRat.ofNat 2)))
                           (QPair.emb (QRat.ofNat 4)) :=
          QPair.eq_trans (QPair.eq_symm (QPair.emb_mul d1 (QRat.ofNat 2) (QRat.ofNat 2)))
            ⟨QRat.eq_symm (QRat.ofNat_mul 2 2), QRat.eq_refl QRat.zero⟩
        exact QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl Y)
            (QPair.eq_trans s1 (QPair.mul_congr d1 s2 (QPair.eq_refl X))))
          (QPair.eq_trans (QPair.mul_left_comm d1 Y (QPair.emb (QRat.ofNat 4)) X)
            (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.mul_comm d1 Y X)))
      have hid : QPair.eq (QPair.add (QPair.mul d1 M M) (QPair.mul d1 (QPair.emb (QRat.ofNat 4)) (QPair.mul d1 X Y)))
                          (QPair.mul d1 (QPair.add X Y) (QPair.add X Y)) := by
        have hM2 : QPair.eq (QPair.mul d1 M M)
            (QPair.add (QPair.add (QPair.mul d1 X X) (QPair.neg (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 X Y))))
                       (QPair.mul d1 Y Y)) :=
          QPair.eq_trans (QPair.sq_add d1 X (QPair.neg Y))
            (QPair.add_congr
              (QPair.add_congr (QPair.eq_refl _)
                (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.mul_neg_right d1 X Y))
                  (QPair.mul_neg_right d1 _ _)))
              (QPair.neg_mul_neg d1 Y Y))
        have h4eq : QPair.eq (QPair.mul d1 (QPair.emb (QRat.ofNat 4)) (QPair.mul d1 X Y))
                             (QPair.add (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 X Y))
                                        (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 X Y))) := by
          have h4e : QPair.eq (QPair.emb (QRat.ofNat 4)) (QPair.emb (QRat.add (QRat.ofNat 2) (QRat.ofNat 2))) :=
            ⟨QRat.ofNat_add 2 2, QRat.eq_refl QRat.zero⟩
          exact QPair.eq_trans
            (QPair.mul_congr d1 (QPair.eq_trans h4e (QPair.emb_add (QRat.ofNat 2) (QRat.ofNat 2)))
              (QPair.eq_refl (QPair.mul d1 X Y)))
            (QPair.add_mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 X Y))
        have hsum1 : QPair.eq
            (QPair.add (QPair.add (QPair.add (QPair.mul d1 X X) (QPair.neg (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 X Y))))
                                  (QPair.mul d1 Y Y))
                       (QPair.add (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 X Y))
                                  (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 X Y))))
            (QPair.add (QPair.add (QPair.mul d1 X X) (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 X Y)))
                       (QPair.mul d1 Y Y)) := by
          let T := QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 X Y)
          have t1 := QPair.add_assoc (QPair.mul d1 X X) (QPair.neg T) (QPair.mul d1 Y Y)
          have t2 := QPair.add_congr t1 (QPair.eq_refl (QPair.add T T))
          have t3 := QPair.add_assoc (QPair.mul d1 X X) (QPair.add (QPair.neg T) (QPair.mul d1 Y Y)) (QPair.add T T)
          have t4 := QPair.add_add_add_comm (QPair.neg T) (QPair.mul d1 Y Y) T T
          have t5 := QPair.eq_trans t4
            (QPair.eq_trans (QPair.add_congr (QPair.neg_add_self T) (QPair.add_comm (QPair.mul d1 Y Y) T))
              (QPair.zero_add (QPair.add T (QPair.mul d1 Y Y))))
          exact QPair.eq_trans (QPair.eq_trans t2 t3)
            (QPair.eq_trans (QPair.add_congr (QPair.eq_refl (QPair.mul d1 X X)) t5)
              (QPair.eq_symm (QPair.add_assoc (QPair.mul d1 X X) T (QPair.mul d1 Y Y))))
        exact QPair.eq_trans (QPair.add_congr hM2 h4eq)
          (QPair.eq_trans hsum1 (QPair.eq_symm (QPair.sq_add d1 X Y)))
      have hgt : QPair.lt d1 (QPair.mul d1 Y (QPair.mul d1 twoU twoU))
                             (QPair.mul d1 (QPair.mul d1 (QPair.sub z.u eps) (QPair.sub z.u eps)) (QPair.mul d1 twoU twoU)) := by
        have hlt1 := QPair.add_lt_add_right d1 (QPair.mul d1 (QPair.emb (QRat.ofNat 4)) (QPair.mul d1 X Y))
          ((QPair.pos_iff_zero_lt d1 _).mp (QPair.mul_pos hi.hd1 hM hM))
        exact QPair.lt_congr d1 (QPair.eq_trans (QPair.zero_add _) (QPair.eq_symm h4XY))
          (QPair.eq_trans hid (QPair.eq_symm hR)) hlt1
      exact (QPair.mul_lt_mul_of_pos_right_iff hi.hd1 htwoU2).mp hgt
    exact Or.inr (Or.inl ⟨hsub_pos, hvlt, hdom'⟩)
  | Or.inr (Or.inr ⟨hult, hpv, hdom⟩) =>
    let A := QPair.neg z.u
    have hA : QPair.Pos d1 A := (QPair.neg_pos_iff d1 z.u).mpr hult
    have hA2 : QPair.lt d1 (QPair.mul d1 A A) (QPair.mul d1 D2 (QPair.mul d1 z.v z.v)) :=
      QPair.lt_congr d1 (QPair.eq_symm (QPair.neg_mul_neg d1 z.u z.u)) (QPair.eq_refl _) hdom
    let M := QPair.sub (QPair.mul d1 D2 (QPair.mul d1 z.v z.v)) (QPair.mul d1 A A)
    have hM : QPair.Pos d1 M := hA2
    let twoA := QPair.mul d1 (QPair.emb (QRat.ofNat 2)) A
    have h2 : QPair.Pos d1 (QPair.emb (QRat.ofNat 2)) :=
      (QPair.pos_emb_iff d1 _).mpr ((QRat.ofNat_pos_iff 2).mpr (nat_zero_lt_succ 1))
    have h2A : QPair.Pos d1 twoA := QPair.mul_pos hi.hd1 h2 hA
    let Den := QPair.add (QPair.add twoA M) QPair.one
    have hDen : QPair.Pos d1 Den := QPair.pos_add hi.hd1 (QPair.pos_add hi.hd1 h2A hM) (QPair.pos_one d1)
    have hDen_ne : ¬ QPair.eq Den QPair.zero := QPair.pos_not_zero d1 Den hDen
    let eps := QPair.mul d1 M (QPair.inv d1 Den)
    have heps : QPair.Pos d1 eps := QPair.mul_pos hi.hd1 hM (QPair.inv_pos hi.hd1 hDen)
    refine ⟨eps, heps, ?_⟩
    have hsub_lt : QPair.lt d1 (QPair.sub z.u eps) QPair.zero := by
      have heq : QPair.eq (QPair.neg (QPair.sub z.u eps)) (QPair.add A eps) :=
        QPair.eq_trans (QPair.neg_sub z.u eps) (QPair.add_comm eps A)
      exact (QPair.neg_pos_iff d1 (QPair.sub z.u eps)).mp
        (QPair.pos_congr d1 (QPair.eq_symm heq) (QPair.pos_add hi.hd1 hA heps))
    have hM_lt_Den : QPair.lt d1 M Den := by
      have h1 : QPair.lt d1 M (QPair.add twoA M) :=
        QPair.lt_congr d1 (QPair.zero_add M) (QPair.eq_refl _)
          (QPair.add_lt_add_right d1 M ((QPair.pos_iff_zero_lt d1 _).mp h2A))
      have h2' : QPair.lt d1 (QPair.add twoA M) Den :=
        QPair.lt_congr d1 (QPair.add_zero _) (QPair.eq_refl _)
          (QPair.add_lt_add_left d1 (QPair.add twoA M) ((QPair.pos_iff_zero_lt d1 _).mp (QPair.pos_one d1)))
      exact QPair.lt_trans hi.hd1 h1 h2'
    have heps_lt_one : QPair.lt d1 eps QPair.one :=
      QPair.lt_congr d1 (QPair.eq_refl _) (QPair.mul_inv_cancel hi.hd1 hDen_ne)
        (QPair.mul_lt_mul_of_pos_right hi.hd1 (QPair.inv_pos hi.hd1 hDen) hM_lt_Den)
    have h2A_eps_lt_Den : QPair.lt d1 (QPair.add twoA eps) Den :=
      QPair.lt_trans hi.hd1 (QPair.add_lt_add_left d1 twoA heps_lt_one)
        (QPair.lt_congr d1 (QPair.add_congr (QPair.add_zero twoA) (QPair.eq_refl _)) (QPair.eq_refl _)
          (QPair.add_lt_add_right d1 QPair.one
            (QPair.add_lt_add_left d1 twoA ((QPair.pos_iff_zero_lt d1 _).mp hM))))
    have hinc_lt_M : QPair.lt d1 (QPair.mul d1 eps (QPair.add twoA eps)) M := by
      have s := QPair.mul_lt_mul_of_pos_left hi.hd1 heps h2A_eps_lt_Den
      have eR : QPair.eq (QPair.mul d1 eps Den) M :=
        QPair.eq_trans (QPair.mul_assoc d1 M (QPair.inv d1 Den) Den)
          (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_refl M)
            (QPair.eq_trans (QPair.mul_comm d1 (QPair.inv d1 Den) Den) (QPair.mul_inv_cancel hi.hd1 hDen_ne)))
            (QPair.mul_one d1 M))
      exact QPair.lt_congr d1 (QPair.eq_refl _) eR s
    have hAeps_sq : QPair.lt d1 (QPair.mul d1 (QPair.add A eps) (QPair.add A eps))
                                (QPair.mul d1 D2 (QPair.mul d1 z.v z.v)) := by
      have h1 := QPair.add_lt_add_left d1 (QPair.mul d1 A A) hinc_lt_M
      have eL : QPair.eq (QPair.add (QPair.mul d1 A A) (QPair.mul d1 eps (QPair.add twoA eps)))
                         (QPair.mul d1 (QPair.add A eps) (QPair.add A eps)) := by
        have s1 := QPair.mul_add d1 eps twoA eps
        have s2 : QPair.eq (QPair.mul d1 eps twoA) (QPair.mul d1 (QPair.emb (QRat.ofNat 2)) (QPair.mul d1 A eps)) :=
          QPair.eq_trans (QPair.mul_comm d1 eps twoA) (QPair.mul_assoc d1 (QPair.emb (QRat.ofNat 2)) A eps)
        exact QPair.eq_trans (QPair.add_congr (QPair.eq_refl _) (QPair.eq_trans s1 (QPair.add_congr s2 (QPair.eq_refl _))))
          (QPair.eq_trans (QPair.eq_symm (QPair.add_assoc _ _ _)) (QPair.eq_symm (QPair.sq_add d1 A eps)))
      have eR : QPair.eq (QPair.add (QPair.mul d1 A A) M) (QPair.mul d1 D2 (QPair.mul d1 z.v z.v)) :=
        QPair.eq_trans (QPair.add_comm _ _) (QPair.sub_add_cancel _ _)
      exact QPair.lt_congr d1 eL eR h1
    have hdom' : QPair.lt d1 (QPair.mul d1 (QPair.sub z.u eps) (QPair.sub z.u eps))
                             (QPair.mul d1 D2 (QPair.mul d1 z.v z.v)) := by
      have heq : QPair.eq (QPair.neg (QPair.sub z.u eps)) (QPair.add A eps) :=
        QPair.eq_trans (QPair.neg_sub z.u eps) (QPair.add_comm eps A)
      exact QPair.lt_congr d1
        (QPair.eq_trans (QPair.mul_congr d1 (QPair.eq_symm heq) (QPair.eq_symm heq))
          (QPair.neg_mul_neg d1 (QPair.sub z.u eps) (QPair.sub z.u eps)))
        (QPair.eq_refl _) hAeps_sq
    exact Or.inr (Or.inr ⟨hsub_lt, hpv, hdom'⟩)

theorem qq_dense_qpair1 {d1 d2 : Nat} (hi : IndepPair d1 d2) (x y : QQuad) (h : lt d1 d2 x y) :
    ∃ u : QPair, lt d1 d2 x (emb1 u) ∧ lt d1 d2 (emb1 u) y := by
  let ⟨eps, heps, hmargin⟩ := pos_margin hi (sub y x) h
  let ⟨t, ht1, ht2⟩ := approx_sandwich hi x.v eps heps
  refine ⟨QPair.add x.u t, ?_, ?_⟩
  · have heq : eq ⟨t, QPair.neg x.v⟩ (sub (emb1 (QPair.add x.u t)) x) :=
      ⟨QPair.eq_symm (QPair.eq_trans (QPair.add_congr (QPair.add_comm x.u t) (QPair.eq_refl _))
          (QPair.add_sub_cancel t x.u)),
       QPair.eq_symm (QPair.zero_add (QPair.neg x.v))⟩
    exact pos_congr d1 d2 heq ht1
  · have hsum := pos_add hi.hd1 d2 ht2 hmargin
    have heq : eq (add ⟨QPair.sub eps t, x.v⟩ ⟨QPair.sub (QPair.sub y.u x.u) eps, QPair.sub y.v x.v⟩)
                  (sub y (emb1 (QPair.add x.u t))) := by
      constructor
      · have s1 := QPair.add_comm (QPair.sub eps t) (QPair.sub (QPair.sub y.u x.u) eps)
        have s2 := QPair.sub_cancel_mid (QPair.sub y.u x.u) eps t
        have s3 := QPair.eq_trans (QPair.add_assoc y.u (QPair.neg x.u) (QPair.neg t))
          (QPair.add_congr (QPair.eq_refl y.u) (QPair.eq_symm (QPair.neg_add x.u t)))
        exact QPair.eq_trans s1 (QPair.eq_trans s2 s3)
      · exact QPair.eq_trans (QPair.add_comm x.v (QPair.sub y.v x.v))
          (QPair.eq_trans (QPair.sub_add_cancel y.v x.v) (QPair.eq_symm (QPair.add_zero y.v)))
    exact pos_congr d1 d2 heq hsum

theorem qq_dense_qrat {d1 d2 : Nat} (hi : IndepPair d1 d2) (x y : QQuad) (h : lt d1 d2 x y) :
    ∃ q : QRat, lt d1 d2 x (embQ q) ∧ lt d1 d2 (embQ q) y := by
  let ⟨u1, hx1, h1y⟩ := qq_dense_qpair1 hi x y h
  let ⟨u2, h12, h2y⟩ := qq_dense_qpair1 hi (emb1 u1) y h1y
  have hu12 : QPair.lt d1 u1 u2 := (emb1_lt d1 d2 u1 u2).mpr h12
  let ⟨q, hq1, hq2⟩ := QPair.qp_dense hi.hd1 u1 u2 hu12
  refine ⟨q, lt_trans hi.hd1 d2 hx1 ((emb1_lt d1 d2 u1 (QPair.emb q)).mp hq1),
             lt_trans hi.hd1 d2 ((emb1_lt d1 d2 (QPair.emb q) u2).mp hq2) h2y⟩

theorem qq_dense_qpair2 {d1 d2 : Nat} (hi : IndepPair d1 d2) (x y : QQuad) (h : lt d1 d2 x y) :
    ∃ w : QPair, lt d1 d2 x (emb2 w) ∧ lt d1 d2 (emb2 w) y := by
  let ⟨q, hxq, hqy⟩ := qq_dense_qrat hi x y h
  exact ⟨QPair.emb q, hxq, hqy⟩

/-! ## Section 7: Zero-axiom V4 Galois automorphisms (sigma, tau, Phantom Middle pi) -/

def sigma (x : QQuad) : QQuad := ⟨QPair.conj x.u, QPair.conj x.v⟩
def tau (x : QQuad) : QQuad := conj2 x
def pi (x : QQuad) : QQuad := sigma (tau x)

theorem sigma_involutive (x : QQuad) : sigma (sigma x) = x := rfl
theorem tau_involutive (x : QQuad) : tau (tau x) = x := rfl
theorem pi_involutive (x : QQuad) : pi (pi x) = x := rfl
theorem sigma_tau_comm (x : QQuad) : sigma (tau x) = tau (sigma x) := rfl

theorem sigma_add (x y : QQuad) : eq (sigma (add x y)) (add (sigma x) (sigma y)) :=
  ⟨⟨QRat.eq_refl _, QRat.neg_add x.u.b y.u.b⟩, ⟨QRat.eq_refl _, QRat.neg_add x.v.b y.v.b⟩⟩

theorem tau_add (x y : QQuad) : eq (tau (add x y)) (add (tau x) (tau y)) :=
  ⟨QPair.eq_refl _, QPair.neg_add x.v y.v⟩

theorem qpair_conj_mul (d : Nat) (x y : QPair) :
    QPair.eq (QPair.conj (QPair.mul d x y)) (QPair.mul d (QPair.conj x) (QPair.conj y)) :=
  ⟨QRat.add_congr (QRat.eq_refl _)
      (QRat.mul_congr (QRat.eq_refl _) (QRat.eq_symm (qrat_neg_mul_neg x.b y.b))),
   QRat.eq_trans (QRat.neg_add _ _)
      (QRat.add_congr (QRat.eq_symm (QRat.mul_neg x.a y.b)) (QRat.eq_symm (QRat.neg_mul x.b y.a)))⟩

theorem sigma_mul (d1 d2 : Nat) (x y : QQuad) :
    eq (sigma (mul d1 d2 x y)) (mul d1 d2 (sigma x) (sigma y)) := by
  let D2 := QPair.emb (QRat.ofNat d2)
  have hD2_conj : QPair.eq (QPair.conj D2) D2 := ⟨QRat.eq_refl _, QRat.eq_refl QRat.zero⟩
  constructor
  · have h1 : QPair.eq (QPair.conj (QPair.add (QPair.mul d1 x.u y.u) (QPair.mul d1 D2 (QPair.mul d1 x.v y.v))))
                       (QPair.add (QPair.conj (QPair.mul d1 x.u y.u)) (QPair.conj (QPair.mul d1 D2 (QPair.mul d1 x.v y.v)))) :=
      ⟨QRat.eq_refl _, QRat.neg_add _ _⟩
    have h2 := qpair_conj_mul d1 x.u y.u
    have h3 := QPair.eq_trans (qpair_conj_mul d1 D2 (QPair.mul d1 x.v y.v))
      (QPair.mul_congr d1 hD2_conj (qpair_conj_mul d1 x.v y.v))
    exact QPair.eq_trans h1 (QPair.add_congr h2 h3)
  · have h1 : QPair.eq (QPair.conj (QPair.add (QPair.mul d1 x.u y.v) (QPair.mul d1 x.v y.u)))
                       (QPair.add (QPair.conj (QPair.mul d1 x.u y.v)) (QPair.conj (QPair.mul d1 x.v y.u))) :=
      ⟨QRat.eq_refl _, QRat.neg_add _ _⟩
    exact QPair.eq_trans h1 (QPair.add_congr (qpair_conj_mul d1 x.u y.v) (qpair_conj_mul d1 x.v y.u))

theorem tau_mul (d1 d2 : Nat) (x y : QQuad) :
    eq (tau (mul d1 d2 x y)) (mul d1 d2 (tau x) (tau y)) :=
  ⟨QPair.add_congr (QPair.eq_refl _)
      (QPair.mul_congr d1 (QPair.eq_refl _) (QPair.eq_symm (QPair.neg_mul_neg d1 x.v y.v))),
   QPair.eq_trans (QPair.neg_add _ _)
      (QPair.add_congr (QPair.eq_symm (QPair.mul_neg_right d1 x.u y.v))
        (QPair.eq_symm (QPair.neg_mul_left d1 x.v y.u)))⟩

theorem sigma_congr {x y : QQuad} (h : eq x y) : eq (sigma x) (sigma y) :=
  ⟨⟨h.1.1, QRat.neg_congr h.1.2⟩, ⟨h.2.1, QRat.neg_congr h.2.2⟩⟩

theorem pi_mul (d1 d2 : Nat) (x y : QQuad) :
    eq (pi (mul d1 d2 x y)) (mul d1 d2 (pi x) (pi y)) :=
  eq_trans (sigma_congr (tau_mul d1 d2 x y)) (sigma_mul d1 d2 (tau x) (tau y))

/-- The Phantom Middle pi flips both generators s1 and s2, and fixes their product s12 = sqrt(d1*d2). -/
theorem pi_flips_s1 : eq (pi s1) (neg s1) :=
  ⟨⟨QRat.eq_refl QRat.zero, QRat.eq_refl (QRat.neg QRat.one)⟩, ⟨QRat.eq_refl QRat.zero, QRat.eq_refl QRat.zero⟩⟩

theorem pi_flips_s2 : eq (pi s2) (neg s2) :=
  ⟨⟨QRat.eq_refl QRat.zero, QRat.eq_refl QRat.zero⟩, ⟨QRat.eq_refl (QRat.neg QRat.one), QRat.eq_refl QRat.zero⟩⟩

theorem pi_fixes_s12 : eq (pi s12) s12 :=
  ⟨⟨QRat.eq_refl QRat.zero, QRat.eq_refl QRat.zero⟩, ⟨QRat.eq_refl QRat.zero, QRat.eq_refl QRat.one⟩⟩

end QQuad
end OrderedRationalPairs
