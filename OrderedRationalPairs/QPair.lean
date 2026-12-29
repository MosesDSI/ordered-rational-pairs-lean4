import OrderedRationalPairs.QRat

/-!
  OrderedRationalPairs.QPair — Parametric ordered field of rational pairs Q(sqrt(d))
  for any positive non-square d : Nat (NoRatSqrt d).
  Pure polynomial norm dominance, exact rational bisection density, zero axioms, zero NatOps.
-/

namespace OrderedRationalPairs

def NoRatSqrt (d : Nat) : Prop :=
  ∀ p q : Nat, NatLt 0 q → p * p ≠ d * (q * q)

theorem noRatSqrt_ne_zero {d : Nat} (hd : NoRatSqrt d) : d ≠ 0 := by
  intro h0
  apply hd 0 1 (nat_zero_lt_succ 0)
  rw [h0, nat_zero_mul]

theorem noRatSqrt_ne_one {d : Nat} (hd : NoRatSqrt d) : d ≠ 1 := by
  intro h1
  apply hd 1 1 (nat_zero_lt_succ 0)
  rw [h1, nat_one_mul]

theorem noRatSqrt_gt_one {d : Nat} (hd : NoRatSqrt d) : NatLt 1 d := by
  match d with
  | 0 => exact False.elim (noRatSqrt_ne_zero hd rfl)
  | 1 => exact False.elim (noRatSqrt_ne_one hd rfl)
  | k + 2 => exact ⟨k, by rw [nat_succ_add, nat_zero_add, nat_add_comm]⟩

theorem noRatSqrt_pos {d : Nat} (hd : NoRatSqrt d) : NatLt 0 d :=
  natLt_trans (nat_zero_lt_succ 0) (noRatSqrt_gt_one hd)

theorem noRatSqrt_qrat {d : Nat} (hd : NoRatSqrt d) (r : QRat) :
    ¬ QRat.eq (QRat.mul r r) (QRat.ofNat d) := by
  intro heq
  have h1 : DZ.eq (DZ.mul (DZ.mul r.num r.num) DZ.one)
                  (DZ.mul (DZ.ofNat d) (QRat.mul r r).denZ) := heq
  have hL : DZ.eq (DZ.mul (DZ.mul r.num r.num) DZ.one) (DZ.mul r.num r.num) := DZ.mul_one _
  have hden : DZ.eq (QRat.mul r r).denZ (DZ.ofNat (r.den * r.den)) :=
    DZ.eq_trans (QRat.mul_denZ r r) (DZ.eq_symm (DZ.ofNat_mul r.den r.den))
  have hR : DZ.eq (DZ.mul (DZ.ofNat d) (QRat.mul r r).denZ)
                  (DZ.ofNat (d * (r.den * r.den))) :=
    DZ.eq_trans (DZ.mul_congr_right _ hden) (DZ.eq_symm (DZ.ofNat_mul d (r.den * r.den)))
  have hsq : DZ.eq (DZ.mul r.num r.num) (DZ.ofNat (d * (r.den * r.den))) :=
    DZ.eq_trans (DZ.eq_symm hL) (DZ.eq_trans h1 hR)
  match nat_trichotomy r.num.p r.num.m with
  | Or.inl ⟨k, hk⟩ =>
    have hnum : DZ.eq r.num (DZ.neg (DZ.ofNat (k + 1))) := by
      show r.num.p + (k + 1) = 0 + r.num.m
      rw [nat_zero_add]
      exact hk
    have hnn : DZ.eq (DZ.mul r.num r.num) (DZ.ofNat ((k + 1) * (k + 1))) :=
      DZ.eq_trans (DZ.mul_congr hnum hnum)
        (DZ.eq_trans (DZ.neg_mul _ _)
          (DZ.eq_trans (DZ.neg_congr (DZ.mul_neg _ _))
            (DZ.eq_symm (DZ.ofNat_mul (k + 1) (k + 1)))))
    have heqNat : (k + 1) * (k + 1) = d * (r.den * r.den) :=
      (DZ.ofNat_eq_iff _ _).mp (DZ.eq_trans (DZ.eq_symm hnn) hsq)
    exact hd (k + 1) r.den (QRat.den_pos r) heqNat
  | Or.inr (Or.inl hpm) =>
    have h0 : DZ.eq r.num DZ.zero := (DZ.eq_zero_iff r.num).mpr hpm
    have h00 : DZ.eq (DZ.mul r.num r.num) (DZ.ofNat (0 * 0)) :=
      DZ.eq_trans (DZ.mul_congr h0 h0) (DZ.mul_zero DZ.zero)
    have heqNat : 0 * 0 = d * (r.den * r.den) :=
      (DZ.ofNat_eq_iff _ _).mp (DZ.eq_trans (DZ.eq_symm h00) hsq)
    exact hd 0 r.den (QRat.den_pos r) heqNat
  | Or.inr (Or.inr ⟨k, hk⟩) =>
    have hnum : DZ.eq r.num (DZ.ofNat (k + 1)) := by
      show r.num.p + 0 = (k + 1) + r.num.m
      rw [nat_add_zero, nat_add_comm]
      exact hk.symm
    have hnn : DZ.eq (DZ.mul r.num r.num) (DZ.ofNat ((k + 1) * (k + 1))) :=
      DZ.eq_trans (DZ.mul_congr hnum hnum) (DZ.eq_symm (DZ.ofNat_mul (k + 1) (k + 1)))
    have heqNat : (k + 1) * (k + 1) = d * (r.den * r.den) :=
      (DZ.ofNat_eq_iff _ _).mp (DZ.eq_trans (DZ.eq_symm hnn) hsq)
    exact hd (k + 1) r.den (QRat.den_pos r) heqNat

/-! ## Section 1: QRat algebraic helpers for polynomial identities -/

theorem qrat_mul_left_comm (a b c : QRat) :
    QRat.eq (QRat.mul a (QRat.mul b c)) (QRat.mul b (QRat.mul a c)) :=
  QRat.eq_trans (QRat.eq_symm (QRat.mul_assoc a b c))
    (QRat.eq_trans (QRat.mul_congr (QRat.mul_comm a b) (QRat.eq_refl c))
      (QRat.mul_assoc b a c))

theorem qrat_mul_right_comm (a b c : QRat) :
    QRat.eq (QRat.mul (QRat.mul a b) c) (QRat.mul (QRat.mul a c) b) :=
  QRat.eq_trans (QRat.mul_assoc a b c)
    (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl a) (QRat.mul_comm b c))
      (QRat.eq_symm (QRat.mul_assoc a c b)))

theorem qrat_mul_mul_mul_comm (a b c d : QRat) :
    QRat.eq (QRat.mul (QRat.mul a b) (QRat.mul c d))
            (QRat.mul (QRat.mul a c) (QRat.mul b d)) :=
  QRat.eq_trans (QRat.mul_assoc a b (QRat.mul c d))
    (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl a) (qrat_mul_left_comm b c d))
      (QRat.eq_symm (QRat.mul_assoc a c (QRat.mul b d))))

theorem qrat_add_left_comm (a b c : QRat) :
    QRat.eq (QRat.add a (QRat.add b c)) (QRat.add b (QRat.add a c)) :=
  QRat.eq_trans (QRat.eq_symm (QRat.add_assoc a b c))
    (QRat.eq_trans (QRat.add_congr (QRat.add_comm a b) (QRat.eq_refl c))
      (QRat.add_assoc b a c))

theorem qrat_add_add_add_comm (a b c d : QRat) :
    QRat.eq (QRat.add (QRat.add a b) (QRat.add c d))
            (QRat.add (QRat.add a c) (QRat.add b d)) :=
  QRat.eq_trans (QRat.add_assoc a b (QRat.add c d))
    (QRat.eq_trans (QRat.add_congr (QRat.eq_refl a) (qrat_add_left_comm b c d))
      (QRat.eq_symm (QRat.add_assoc a c (QRat.add b d))))

theorem qrat_neg_mul_neg (a b : QRat) :
    QRat.eq (QRat.mul (QRat.neg a) (QRat.neg b)) (QRat.mul a b) :=
  QRat.eq_trans (QRat.neg_mul a (QRat.neg b))
    (QRat.eq_trans (QRat.neg_congr (QRat.mul_neg a b)) (QRat.eq_refl _))

theorem qrat_two_mul (a : QRat) : QRat.eq (QRat.mul (QRat.ofNat 2) a) (QRat.add a a) :=
  QRat.eq_trans (QRat.mul_congr (QRat.ofNat_add 1 1) (QRat.eq_refl a))
    (QRat.eq_trans (QRat.add_mul QRat.one QRat.one a)
      (QRat.add_congr (QRat.one_mul a) (QRat.one_mul a)))

theorem qrat_sq_add (a b : QRat) :
    QRat.eq (QRat.mul (QRat.add a b) (QRat.add a b))
            (QRat.add (QRat.add (QRat.mul a a) (QRat.mul (QRat.ofNat 2) (QRat.mul a b)))
                      (QRat.mul b b)) := by
  have s1 := QRat.add_mul a b (QRat.add a b)
  have s2 := QRat.add_congr (QRat.mul_add a a b) (QRat.mul_add b a b)
  have s3 := QRat.eq_trans (QRat.eq_trans s1 s2)
    (QRat.add_assoc (QRat.mul a a) (QRat.mul a b) (QRat.add (QRat.mul b a) (QRat.mul b b)))
  have s4 := QRat.eq_trans s3
    (QRat.add_congr (QRat.eq_refl _)
      (QRat.eq_trans (QRat.eq_symm (QRat.add_assoc (QRat.mul a b) (QRat.mul b a) (QRat.mul b b)))
        (QRat.add_congr
          (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (QRat.mul_comm b a))
            (QRat.eq_symm (qrat_two_mul (QRat.mul a b))))
          (QRat.eq_refl _))))
  exact QRat.eq_trans s4 (QRat.eq_symm (QRat.add_assoc _ _ _))

theorem qrat_sub_cancel_mid (a b c : QRat) :
    QRat.eq (QRat.add (QRat.sub a b) (QRat.sub b c)) (QRat.sub a c) :=
  QRat.eq_trans (QRat.add_assoc a (QRat.neg b) (QRat.add b (QRat.neg c)))
    (QRat.add_congr (QRat.eq_refl a)
      (QRat.eq_trans (QRat.eq_symm (QRat.add_assoc (QRat.neg b) b (QRat.neg c)))
        (QRat.eq_trans (QRat.add_congr (QRat.neg_add_self b) (QRat.eq_refl _))
          (QRat.zero_add (QRat.neg c)))))

theorem qrat_sub_add_sub_comm (a b c d : QRat) :
    QRat.eq (QRat.add (QRat.sub a b) (QRat.sub c d))
            (QRat.sub (QRat.add a c) (QRat.add b d)) :=
  QRat.eq_trans (qrat_add_add_add_comm a (QRat.neg b) c (QRat.neg d))
    (QRat.add_congr (QRat.eq_refl _) (QRat.eq_symm (QRat.neg_add b d)))

theorem qrat_neg_sub (a b : QRat) : QRat.eq (QRat.neg (QRat.sub a b)) (QRat.sub b a) :=
  QRat.eq_trans (QRat.neg_add a (QRat.neg b)) (QRat.add_comm (QRat.neg a) b)

/-! ## Section 2: Rational-pair structure QPair and field laws -/

set_option genInjectivity false in
structure QPair where
  a : QRat
  b : QRat

namespace QPair

def zero : QPair := ⟨QRat.zero, QRat.zero⟩
def one : QPair := ⟨QRat.one, QRat.zero⟩
def emb (q : QRat) : QPair := ⟨q, QRat.zero⟩
def s : QPair := ⟨QRat.zero, QRat.one⟩

def add (x y : QPair) : QPair := ⟨QRat.add x.a y.a, QRat.add x.b y.b⟩
def neg (x : QPair) : QPair := ⟨QRat.neg x.a, QRat.neg x.b⟩
def sub (x y : QPair) : QPair := add x (neg y)

def mul (d : Nat) (x y : QPair) : QPair :=
  ⟨QRat.add (QRat.mul x.a y.a) (QRat.mul (QRat.ofNat d) (QRat.mul x.b y.b)),
   QRat.add (QRat.mul x.a y.b) (QRat.mul x.b y.a)⟩

def conj (x : QPair) : QPair := ⟨x.a, QRat.neg x.b⟩

def norm (d : Nat) (x : QPair) : QRat :=
  QRat.sub (QRat.mul x.a x.a) (QRat.mul (QRat.ofNat d) (QRat.mul x.b x.b))

def inv (d : Nat) (x : QPair) : QPair :=
  let ninv := QRat.inv (norm d x)
  ⟨QRat.mul x.a ninv, QRat.mul (QRat.neg x.b) ninv⟩

def eq (x y : QPair) : Prop := QRat.eq x.a y.a ∧ QRat.eq x.b y.b

theorem eq_refl (x : QPair) : eq x x := ⟨QRat.eq_refl x.a, QRat.eq_refl x.b⟩

theorem eq_symm {x y : QPair} (h : eq x y) : eq y x := ⟨QRat.eq_symm h.1, QRat.eq_symm h.2⟩

theorem eq_trans {x y z : QPair} (h1 : eq x y) (h2 : eq y z) : eq x z :=
  ⟨QRat.eq_trans h1.1 h2.1, QRat.eq_trans h1.2 h2.2⟩

theorem add_congr {x1 x2 y1 y2 : QPair} (hx : eq x1 x2) (hy : eq y1 y2) :
    eq (add x1 y1) (add x2 y2) :=
  ⟨QRat.add_congr hx.1 hy.1, QRat.add_congr hx.2 hy.2⟩

theorem neg_congr {x y : QPair} (h : eq x y) : eq (neg x) (neg y) :=
  ⟨QRat.neg_congr h.1, QRat.neg_congr h.2⟩

theorem sub_congr {x1 x2 y1 y2 : QPair} (hx : eq x1 x2) (hy : eq y1 y2) :
    eq (sub x1 y1) (sub x2 y2) :=
  add_congr hx (neg_congr hy)

theorem mul_congr (d : Nat) {x1 x2 y1 y2 : QPair} (hx : eq x1 x2) (hy : eq y1 y2) :
    eq (mul d x1 y1) (mul d x2 y2) :=
  ⟨QRat.add_congr (QRat.mul_congr hx.1 hy.1)
      (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_congr hx.2 hy.2)),
   QRat.add_congr (QRat.mul_congr hx.1 hy.2) (QRat.mul_congr hx.2 hy.1)⟩

theorem norm_congr (d : Nat) {x y : QPair} (h : eq x y) :
    QRat.eq (norm d x) (norm d y) :=
  QRat.sub_congr (QRat.mul_congr h.1 h.1)
    (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_congr h.2 h.2))

theorem add_comm (x y : QPair) : eq (add x y) (add y x) :=
  ⟨QRat.add_comm x.a y.a, QRat.add_comm x.b y.b⟩

theorem add_assoc (x y z : QPair) : eq (add (add x y) z) (add x (add y z)) :=
  ⟨QRat.add_assoc x.a y.a z.a, QRat.add_assoc x.b y.b z.b⟩

theorem add_zero (x : QPair) : eq (add x zero) x :=
  ⟨QRat.add_zero x.a, QRat.add_zero x.b⟩

theorem zero_add (x : QPair) : eq (add zero x) x :=
  ⟨QRat.zero_add x.a, QRat.zero_add x.b⟩

theorem add_neg_self (x : QPair) : eq (add x (neg x)) zero :=
  ⟨QRat.add_neg_self x.a, QRat.add_neg_self x.b⟩

theorem neg_add_self (x : QPair) : eq (add (neg x) x) zero :=
  ⟨QRat.neg_add_self x.a, QRat.neg_add_self x.b⟩

theorem sub_self (x : QPair) : eq (sub x x) zero := add_neg_self x

theorem neg_neg (x : QPair) : neg (neg x) = x := rfl

theorem neg_add (x y : QPair) : eq (neg (add x y)) (add (neg x) (neg y)) :=
  ⟨QRat.neg_add x.a y.a, QRat.neg_add x.b y.b⟩

theorem mul_comm (d : Nat) (x y : QPair) : eq (mul d x y) (mul d y x) :=
  ⟨QRat.add_congr (QRat.mul_comm x.a y.a) (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_comm x.b y.b)),
   QRat.eq_trans (QRat.add_comm _ _) (QRat.add_congr (QRat.mul_comm x.b y.a) (QRat.mul_comm x.a y.b))⟩

theorem mul_one (d : Nat) (x : QPair) : eq (mul d x one) x :=
  ⟨QRat.eq_trans
      (QRat.add_congr (QRat.mul_one x.a)
        (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_zero x.b)) (QRat.mul_zero _)))
      (QRat.add_zero x.a),
   QRat.eq_trans
      (QRat.add_congr (QRat.mul_zero x.a) (QRat.mul_one x.b))
      (QRat.zero_add x.b)⟩

theorem one_mul (d : Nat) (x : QPair) : eq (mul d one x) x :=
  eq_trans (mul_comm d one x) (mul_one d x)

theorem mul_zero (d : Nat) (x : QPair) : eq (mul d x zero) zero :=
  ⟨QRat.eq_trans
      (QRat.add_congr (QRat.mul_zero x.a)
        (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_zero x.b)) (QRat.mul_zero _)))
      (QRat.add_zero QRat.zero),
   QRat.eq_trans (QRat.add_congr (QRat.mul_zero x.a) (QRat.mul_zero x.b)) (QRat.add_zero QRat.zero)⟩

theorem zero_mul (d : Nat) (x : QPair) : eq (mul d zero x) zero :=
  eq_trans (mul_comm d zero x) (mul_zero d x)

theorem mul_add (d : Nat) (x y z : QPair) : eq (mul d x (add y z)) (add (mul d x y) (mul d x z)) := by
  constructor
  · have t1 := QRat.mul_add x.a y.a z.a
    have t2 := QRat.eq_trans (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_add x.b y.b z.b))
      (QRat.mul_add (QRat.ofNat d) (QRat.mul x.b y.b) (QRat.mul x.b z.b))
    exact QRat.eq_trans (QRat.add_congr t1 t2) (qrat_add_add_add_comm _ _ _ _)
  · exact QRat.eq_trans (QRat.add_congr (QRat.mul_add x.a y.b z.b) (QRat.mul_add x.b y.a z.a))
      (qrat_add_add_add_comm _ _ _ _)

theorem add_mul (d : Nat) (x y z : QPair) : eq (mul d (add x y) z) (add (mul d x z) (mul d y z)) :=
  eq_trans (mul_comm d (add x y) z)
    (eq_trans (mul_add d z x y) (add_congr (mul_comm d z x) (mul_comm d z y)))

theorem mul_assoc (d : Nat) (x y z : QPair) : eq (mul d (mul d x y) z) (mul d x (mul d y z)) := by
  let D := QRat.ofNat d
  constructor
  · have eL := QRat.add_congr
      (QRat.eq_trans (QRat.add_mul _ _ z.a)
        (QRat.add_congr (QRat.mul_assoc x.a y.a z.a)
          (QRat.eq_trans (QRat.mul_assoc D (QRat.mul x.b y.b) z.a)
            (QRat.mul_congr (QRat.eq_refl D) (QRat.mul_assoc x.b y.b z.a)))))
      (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl D) (QRat.add_mul _ _ z.b))
        (QRat.eq_trans (QRat.mul_add D _ _)
          (QRat.add_congr
            (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl D) (QRat.mul_assoc x.a y.b z.b))
              (qrat_mul_left_comm D x.a (QRat.mul y.b z.b)))
            (QRat.mul_congr (QRat.eq_refl D) (QRat.mul_assoc x.b y.a z.b)))))
    have eR := QRat.add_congr
      (QRat.mul_add x.a (QRat.mul y.a z.a) (QRat.mul D (QRat.mul y.b z.b)))
      (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl D) (QRat.mul_add x.b _ _))
        (QRat.mul_add D (QRat.mul x.b (QRat.mul y.a z.b)) (QRat.mul x.b (QRat.mul y.b z.a))))
    exact QRat.eq_trans eL
      (QRat.eq_trans (qrat_add_add_add_comm _ _ _ _)
        (QRat.eq_trans
          (QRat.add_congr (QRat.eq_refl _)
            (QRat.add_comm _ _))
          (QRat.eq_symm eR)))
  · have eL := QRat.add_congr
      (QRat.eq_trans (QRat.add_mul _ _ z.b)
        (QRat.add_congr (QRat.mul_assoc x.a y.a z.b)
          (QRat.eq_trans (QRat.mul_assoc D (QRat.mul x.b y.b) z.b)
            (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl D) (QRat.mul_assoc x.b y.b z.b))
              (qrat_mul_left_comm D x.b (QRat.mul y.b z.b))))))
      (QRat.eq_trans (QRat.add_mul _ _ z.a)
        (QRat.add_congr (QRat.mul_assoc x.a y.b z.a) (QRat.mul_assoc x.b y.a z.a)))
    have eR := QRat.add_congr
      (QRat.mul_add x.a (QRat.mul y.a z.b) (QRat.mul y.b z.a))
      (QRat.mul_add x.b (QRat.mul y.a z.a) (QRat.mul D (QRat.mul y.b z.b)))
    exact QRat.eq_trans eL
      (QRat.eq_trans (qrat_add_add_add_comm _ _ _ _)
        (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (QRat.add_comm _ _))
          (QRat.eq_symm eR)))

theorem s_mul_s (d : Nat) : eq (mul d s s) (emb (QRat.ofNat d)) :=
  ⟨QRat.eq_trans
      (QRat.add_congr (QRat.mul_zero QRat.zero)
        (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_one QRat.one))
          (QRat.mul_one (QRat.ofNat d))))
      (QRat.zero_add (QRat.ofNat d)),
   QRat.eq_trans (QRat.add_congr (QRat.zero_mul QRat.one) (QRat.mul_zero QRat.one))
      (QRat.add_zero QRat.zero)⟩

theorem emb_add (q1 q2 : QRat) : eq (emb (QRat.add q1 q2)) (add (emb q1) (emb q2)) :=
  ⟨QRat.eq_refl _, QRat.eq_symm (QRat.add_zero QRat.zero)⟩

theorem emb_mul (d : Nat) (q1 q2 : QRat) : eq (emb (QRat.mul q1 q2)) (mul d (emb q1) (emb q2)) :=
  ⟨QRat.eq_symm (QRat.eq_trans
      (QRat.add_congr (QRat.eq_refl _)
        (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_zero QRat.zero)) (QRat.mul_zero _)))
      (QRat.add_zero _)),
   QRat.eq_symm (QRat.eq_trans (QRat.add_congr (QRat.mul_zero q1) (QRat.zero_mul q2))
      (QRat.add_zero QRat.zero))⟩

theorem emb_inj {q1 q2 : QRat} (h : eq (emb q1) (emb q2)) : QRat.eq q1 q2 := h.1

theorem norm_eq_zero_iff {d : Nat} (hd : NoRatSqrt d) (x : QPair) :
    QRat.eq (norm d x) QRat.zero ↔ eq x zero := by
  constructor
  · intro hn
    have hsq : QRat.eq (QRat.mul x.a x.a) (QRat.mul (QRat.ofNat d) (QRat.mul x.b x.b)) :=
      QRat.eq_trans (QRat.eq_symm (QRat.sub_add_cancel (QRat.mul x.a x.a) (QRat.mul (QRat.ofNat d) (QRat.mul x.b x.b))))
        (QRat.eq_trans (QRat.add_congr hn (QRat.eq_refl _)) (QRat.zero_add _))
    match QRat.trichotomy x.b QRat.zero with
    | Or.inr (Or.inl hb0) =>
      have ha2 : QRat.eq (QRat.mul x.a x.a) QRat.zero :=
        QRat.eq_trans hsq
          (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_congr hb0 hb0))
            (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_zero QRat.zero))
              (QRat.mul_zero _)))
      have ha0 : QRat.eq x.a QRat.zero :=
        match QRat.mul_eq_zero_iff.mp ha2 with
        | Or.inl h => h
        | Or.inr h => h
      exact ⟨ha0, hb0⟩
    | Or.inl hblt =>
      have hbne : ¬ QRat.eq x.b QRat.zero :=
        fun h0 => QRat.lt_irrefl QRat.zero (QRat.lt_congr h0 (QRat.eq_refl QRat.zero) hblt)
      let r := QRat.mul x.a (QRat.inv x.b)
      have hr2 : QRat.eq (QRat.mul r r) (QRat.ofNat d) := by
        have s1 := qrat_mul_mul_mul_comm x.a (QRat.inv x.b) x.a (QRat.inv x.b)
        have s2 := QRat.mul_congr hsq (QRat.eq_refl (QRat.mul (QRat.inv x.b) (QRat.inv x.b)))
        have s3 := QRat.eq_trans (QRat.mul_assoc (QRat.ofNat d) (QRat.mul x.b x.b) (QRat.mul (QRat.inv x.b) (QRat.inv x.b)))
          (QRat.mul_congr (QRat.eq_refl _)
            (QRat.eq_trans (qrat_mul_mul_mul_comm x.b x.b (QRat.inv x.b) (QRat.inv x.b))
              (QRat.eq_trans (QRat.mul_congr (QRat.mul_inv_cancel hbne) (QRat.mul_inv_cancel hbne))
                (QRat.mul_one QRat.one))))
        exact QRat.eq_trans s1 (QRat.eq_trans s2 (QRat.eq_trans s3 (QRat.mul_one _)))
      exact False.elim (noRatSqrt_qrat hd r hr2)
    | Or.inr (Or.inr hbgt) =>
      have hbne : ¬ QRat.eq x.b QRat.zero :=
        fun h0 => QRat.lt_irrefl QRat.zero (QRat.lt_congr (QRat.eq_refl QRat.zero) h0 hbgt)
      let r := QRat.mul x.a (QRat.inv x.b)
      have hr2 : QRat.eq (QRat.mul r r) (QRat.ofNat d) := by
        have s1 := qrat_mul_mul_mul_comm x.a (QRat.inv x.b) x.a (QRat.inv x.b)
        have s2 := QRat.mul_congr hsq (QRat.eq_refl (QRat.mul (QRat.inv x.b) (QRat.inv x.b)))
        have s3 := QRat.eq_trans (QRat.mul_assoc (QRat.ofNat d) (QRat.mul x.b x.b) (QRat.mul (QRat.inv x.b) (QRat.inv x.b)))
          (QRat.mul_congr (QRat.eq_refl _)
            (QRat.eq_trans (qrat_mul_mul_mul_comm x.b x.b (QRat.inv x.b) (QRat.inv x.b))
              (QRat.eq_trans (QRat.mul_congr (QRat.mul_inv_cancel hbne) (QRat.mul_inv_cancel hbne))
                (QRat.mul_one QRat.one))))
        exact QRat.eq_trans s1 (QRat.eq_trans s2 (QRat.eq_trans s3 (QRat.mul_one _)))
      exact False.elim (noRatSqrt_qrat hd r hr2)
  · intro hx
    have h0 := norm_congr d hx
    have hz : QRat.eq (norm d zero) QRat.zero :=
      QRat.eq_trans (QRat.sub_congr (QRat.mul_zero QRat.zero)
        (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_zero QRat.zero)) (QRat.mul_zero _)))
        (QRat.sub_self QRat.zero)
    exact QRat.eq_trans h0 hz

theorem mul_inv_cancel {d : Nat} (hd : NoRatSqrt d) {x : QPair} (hx : ¬ eq x zero) :
    eq (mul d x (inv d x)) one := by
  have hn : ¬ QRat.eq (norm d x) QRat.zero := fun h0 => hx ((norm_eq_zero_iff hd x).mp h0)
  let ninv := QRat.inv (norm d x)
  constructor
  · have t1 : QRat.eq (QRat.mul x.a (QRat.mul x.a ninv)) (QRat.mul (QRat.mul x.a x.a) ninv) :=
      QRat.eq_symm (QRat.mul_assoc x.a x.a ninv)
    have t2 : QRat.eq (QRat.mul (QRat.ofNat d) (QRat.mul x.b (QRat.mul (QRat.neg x.b) ninv)))
                      (QRat.mul (QRat.neg (QRat.mul (QRat.ofNat d) (QRat.mul x.b x.b))) ninv) := by
      have s1 := QRat.mul_congr (QRat.eq_refl (QRat.ofNat d))
        (QRat.eq_trans (QRat.eq_symm (QRat.mul_assoc x.b (QRat.neg x.b) ninv))
          (QRat.mul_congr (QRat.mul_neg x.b x.b) (QRat.eq_refl ninv)))
      have s2 := QRat.eq_trans (QRat.eq_symm (QRat.mul_assoc (QRat.ofNat d) (QRat.neg (QRat.mul x.b x.b)) ninv))
        (QRat.mul_congr (QRat.mul_neg (QRat.ofNat d) (QRat.mul x.b x.b)) (QRat.eq_refl ninv))
      exact QRat.eq_trans s1 s2
    exact QRat.eq_trans (QRat.add_congr t1 t2)
      (QRat.eq_trans (QRat.eq_symm (QRat.add_mul _ _ ninv)) (QRat.mul_inv_cancel hn))
  · have t1 : QRat.eq (QRat.mul x.a (QRat.mul (QRat.neg x.b) ninv))
                      (QRat.neg (QRat.mul (QRat.mul x.a x.b) ninv)) :=
      QRat.eq_trans (QRat.eq_symm (QRat.mul_assoc x.a (QRat.neg x.b) ninv))
        (QRat.eq_trans (QRat.mul_congr (QRat.mul_neg x.a x.b) (QRat.eq_refl ninv))
          (QRat.neg_mul (QRat.mul x.a x.b) ninv))
    have t2 : QRat.eq (QRat.mul x.b (QRat.mul x.a ninv))
                      (QRat.mul (QRat.mul x.a x.b) ninv) :=
      QRat.eq_trans (QRat.eq_symm (QRat.mul_assoc x.b x.a ninv))
        (QRat.mul_congr (QRat.mul_comm x.b x.a) (QRat.eq_refl ninv))
    exact QRat.eq_trans (QRat.add_congr t1 t2) (QRat.neg_add_self _)

/-! ## Section 3: Total order via pure polynomial norm dominance (zero R) -/

def Pos (d : Nat) (x : QPair) : Prop :=
  (QRat.nonneg x.a ∧ QRat.nonneg x.b ∧ (QRat.pos x.a ∨ QRat.pos x.b))
  ∨ (QRat.pos x.a ∧ QRat.lt x.b QRat.zero ∧
      QRat.lt (QRat.mul (QRat.ofNat d) (QRat.mul x.b x.b)) (QRat.mul x.a x.a))
  ∨ (QRat.lt x.a QRat.zero ∧ QRat.pos x.b ∧
      QRat.lt (QRat.mul x.a x.a) (QRat.mul (QRat.ofNat d) (QRat.mul x.b x.b)))

def lt (d : Nat) (x y : QPair) : Prop := Pos d (sub y x)
def le (d : Nat) (x y : QPair) : Prop := lt d x y ∨ eq x y

theorem pos_congr (d : Nat) {x y : QPair} (h : eq x y) (hx : Pos d x) : Pos d y := by
  match hx with
  | Or.inl ⟨ha, hb, hab⟩ =>
    exact Or.inl ⟨QRat.nonneg_congr h.1 ha, QRat.nonneg_congr h.2 hb,
      match hab with
      | Or.inl hpa => Or.inl (QRat.pos_congr h.1 hpa)
      | Or.inr hpb => Or.inr (QRat.pos_congr h.2 hpb)⟩
  | Or.inr (Or.inl ⟨ha, hb, hdom⟩) =>
    exact Or.inr (Or.inl ⟨QRat.pos_congr h.1 ha,
      QRat.lt_congr h.2 (QRat.eq_refl QRat.zero) hb,
      QRat.lt_congr (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_congr h.2 h.2))
        (QRat.mul_congr h.1 h.1) hdom⟩)
  | Or.inr (Or.inr ⟨ha, hb, hdom⟩) =>
    exact Or.inr (Or.inr ⟨QRat.lt_congr h.1 (QRat.eq_refl QRat.zero) ha,
      QRat.pos_congr h.2 hb,
      QRat.lt_congr (QRat.mul_congr h.1 h.1)
        (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_congr h.2 h.2)) hdom⟩)

theorem lt_congr (d : Nat) {x1 x2 y1 y2 : QPair} (hx : eq x1 x2) (hy : eq y1 y2)
    (h : lt d x1 y1) : lt d x2 y2 :=
  pos_congr d (sub_congr hy hx) h

theorem le_congr (d : Nat) {x1 x2 y1 y2 : QPair} (hx : eq x1 x2) (hy : eq y1 y2)
    (h : le d x1 y1) : le d x2 y2 :=
  match h with
  | Or.inl hlt => Or.inl (lt_congr d hx hy hlt)
  | Or.inr heq => Or.inr (eq_trans (eq_symm hx) (eq_trans heq hy))

theorem pos_not_zero (d : Nat) (x : QPair) (h : Pos d x) : ¬ eq x zero := by
  intro hz
  have hz' : Pos d zero := pos_congr d hz h
  match hz' with
  | Or.inl ⟨_, _, Or.inl hpa⟩ => exact natLt_irrefl 0 hpa
  | Or.inl ⟨_, _, Or.inr hpb⟩ => exact natLt_irrefl 0 hpb
  | Or.inr (Or.inl ⟨hpa, _, _⟩) => exact natLt_irrefl 0 hpa
  | Or.inr (Or.inr ⟨_, hpb, _⟩) => exact natLt_irrefl 0 hpb

theorem pos_trichotomy {d : Nat} (hd : NoRatSqrt d) (z : QPair) :
    Pos d z ∨ eq z zero ∨ Pos d (neg z) := by
  have hsq_ne : ∀ (a b : QRat), ¬ QRat.eq b QRat.zero →
      ¬ QRat.eq (QRat.mul a a) (QRat.mul (QRat.ofNat d) (QRat.mul b b)) := by
    intro a b hb hsq
    have hnorm : QRat.eq (norm d ⟨a, b⟩) QRat.zero :=
      QRat.eq_trans (QRat.sub_congr hsq (QRat.eq_refl _)) (QRat.sub_self _)
    exact hb ((norm_eq_zero_iff hd ⟨a, b⟩).mp hnorm).2
  match QRat.trichotomy z.a QRat.zero, QRat.trichotomy z.b QRat.zero with
  | Or.inr (Or.inl ha0), Or.inr (Or.inl hb0) =>
    exact Or.inr (Or.inl ⟨ha0, hb0⟩)
  | Or.inr (Or.inr hagt), Or.inr (Or.inl hb0) =>
    have hpa : QRat.pos z.a := (QRat.pos_iff_zero_lt z.a).mpr hagt
    exact Or.inl (Or.inl ⟨natLe_of_lt hpa, QRat.nonneg_congr (QRat.eq_symm hb0) (natLe_refl 0), Or.inl hpa⟩)
  | Or.inr (Or.inl ha0), Or.inr (Or.inr hbgt) =>
    have hpb : QRat.pos z.b := (QRat.pos_iff_zero_lt z.b).mpr hbgt
    exact Or.inl (Or.inl ⟨QRat.nonneg_congr (QRat.eq_symm ha0) (natLe_refl 0), natLe_of_lt hpb, Or.inr hpb⟩)
  | Or.inr (Or.inr hagt), Or.inr (Or.inr hbgt) =>
    have hpa : QRat.pos z.a := (QRat.pos_iff_zero_lt z.a).mpr hagt
    have hpb : QRat.pos z.b := (QRat.pos_iff_zero_lt z.b).mpr hbgt
    exact Or.inl (Or.inl ⟨natLe_of_lt hpa, natLe_of_lt hpb, Or.inl hpa⟩)
  | Or.inl halt, Or.inr (Or.inl hb0) =>
    have hpna : QRat.pos (QRat.neg z.a) := (QRat.neg_pos_iff z.a).mpr halt
    have hnb0 : QRat.nonneg (QRat.neg z.b) :=
      QRat.nonneg_congr (QRat.eq_symm (QRat.neg_congr hb0)) (natLe_refl 0)
    exact Or.inr (Or.inr (Or.inl ⟨natLe_of_lt hpna, hnb0, Or.inl hpna⟩))
  | Or.inr (Or.inl ha0), Or.inl hblt =>
    have hpnb : QRat.pos (QRat.neg z.b) := (QRat.neg_pos_iff z.b).mpr hblt
    have hna0 : QRat.nonneg (QRat.neg z.a) :=
      QRat.nonneg_congr (QRat.eq_symm (QRat.neg_congr ha0)) (natLe_refl 0)
    exact Or.inr (Or.inr (Or.inl ⟨hna0, natLe_of_lt hpnb, Or.inr hpnb⟩))
  | Or.inl halt, Or.inl hblt =>
    have hpna : QRat.pos (QRat.neg z.a) := (QRat.neg_pos_iff z.a).mpr halt
    have hpnb : QRat.pos (QRat.neg z.b) := (QRat.neg_pos_iff z.b).mpr hblt
    exact Or.inr (Or.inr (Or.inl ⟨natLe_of_lt hpna, natLe_of_lt hpnb, Or.inl hpna⟩))
  | Or.inr (Or.inr hagt), Or.inl hblt =>
    have hpa : QRat.pos z.a := (QRat.pos_iff_zero_lt z.a).mpr hagt
    have hbne : ¬ QRat.eq z.b QRat.zero :=
      fun h0 => QRat.lt_irrefl QRat.zero (QRat.lt_congr h0 (QRat.eq_refl _) hblt)
    match QRat.trichotomy (QRat.mul (QRat.ofNat d) (QRat.mul z.b z.b)) (QRat.mul z.a z.a) with
    | Or.inl hdom => exact Or.inl (Or.inr (Or.inl ⟨hpa, hblt, hdom⟩))
    | Or.inr (Or.inl heq) => exact False.elim (hsq_ne z.a z.b hbne (QRat.eq_symm heq))
    | Or.inr (Or.inr hdom) =>
      have hna : QRat.lt (QRat.neg z.a) QRat.zero := (QRat.neg_lt_neg_iff QRat.zero z.a).mpr hagt
      have hnb : QRat.pos (QRat.neg z.b) := (QRat.neg_pos_iff z.b).mpr hblt
      have hdom' : QRat.lt (QRat.mul (QRat.neg z.a) (QRat.neg z.a))
                           (QRat.mul (QRat.ofNat d) (QRat.mul (QRat.neg z.b) (QRat.neg z.b))) :=
        QRat.lt_congr (QRat.eq_symm (qrat_neg_mul_neg z.a z.a))
          (QRat.mul_congr (QRat.eq_refl _) (QRat.eq_symm (qrat_neg_mul_neg z.b z.b))) hdom
      exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hna, hnb, hdom'⟩)))
  | Or.inl halt, Or.inr (Or.inr hbgt) =>
    have hpb : QRat.pos z.b := (QRat.pos_iff_zero_lt z.b).mpr hbgt
    have hbne : ¬ QRat.eq z.b QRat.zero :=
      fun h0 => QRat.lt_irrefl QRat.zero (QRat.lt_congr (QRat.eq_refl _) h0 hbgt)
    match QRat.trichotomy (QRat.mul z.a z.a) (QRat.mul (QRat.ofNat d) (QRat.mul z.b z.b)) with
    | Or.inl hdom => exact Or.inl (Or.inr (Or.inr ⟨halt, hpb, hdom⟩))
    | Or.inr (Or.inl heq) => exact False.elim (hsq_ne z.a z.b hbne heq)
    | Or.inr (Or.inr hdom) =>
      have hna : QRat.pos (QRat.neg z.a) := (QRat.neg_pos_iff z.a).mpr halt
      have hnb : QRat.lt (QRat.neg z.b) QRat.zero := (QRat.neg_lt_neg_iff QRat.zero z.b).mpr hbgt
      have hdom' : QRat.lt (QRat.mul (QRat.ofNat d) (QRat.mul (QRat.neg z.b) (QRat.neg z.b)))
                           (QRat.mul (QRat.neg z.a) (QRat.neg z.a)) :=
        QRat.lt_congr (QRat.mul_congr (QRat.eq_refl _) (QRat.eq_symm (qrat_neg_mul_neg z.b z.b)))
          (QRat.eq_symm (qrat_neg_mul_neg z.a z.a)) hdom
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hna, hnb, hdom'⟩)))

/-! ## Section 4: Generalized polynomial dominance certificates & pos_add -/

/-- Exact polynomial certificate:
    (U*V)^2 - (A*B)^2 = (U^2 - d*B^2)*V^2 + (d*V^2 - A^2)*B^2 > 0. -/
theorem dominance_mul_lt (d : Nat) {U B A V : QRat}
    (hU : QRat.pos U) (hB : QRat.pos B) (_ : QRat.pos A) (hV : QRat.pos V)
    (h1 : QRat.lt (QRat.mul (QRat.ofNat d) (QRat.mul B B)) (QRat.mul U U))
    (h2 : QRat.lt (QRat.mul A A) (QRat.mul (QRat.ofNat d) (QRat.mul V V))) :
    QRat.lt (QRat.mul A B) (QRat.mul U V) := by
  let D := QRat.ofNat d
  have hp1 : QRat.pos (QRat.sub (QRat.mul U U) (QRat.mul D (QRat.mul B B))) :=
    (QRat.lt_iff_pos_sub _ _).mp h1
  have hp2 : QRat.pos (QRat.sub (QRat.mul D (QRat.mul V V)) (QRat.mul A A)) :=
    (QRat.lt_iff_pos_sub _ _).mp h2
  have hsum : QRat.pos
      (QRat.add (QRat.mul (QRat.sub (QRat.mul U U) (QRat.mul D (QRat.mul B B))) (QRat.mul V V))
                (QRat.mul (QRat.sub (QRat.mul D (QRat.mul V V)) (QRat.mul A A)) (QRat.mul B B))) :=
    QRat.pos_add (QRat.mul_pos hp1 (QRat.mul_pos hV hV)) (QRat.mul_pos hp2 (QRat.mul_pos hB hB))
  have hid : QRat.eq
      (QRat.add (QRat.mul (QRat.sub (QRat.mul U U) (QRat.mul D (QRat.mul B B))) (QRat.mul V V))
                (QRat.mul (QRat.sub (QRat.mul D (QRat.mul V V)) (QRat.mul A A)) (QRat.mul B B)))
      (QRat.sub (QRat.mul (QRat.mul U V) (QRat.mul U V))
                (QRat.mul (QRat.mul A B) (QRat.mul A B))) := by
    have t1 := QRat.sub_mul (QRat.mul U U) (QRat.mul D (QRat.mul B B)) (QRat.mul V V)
    have t2 := QRat.sub_mul (QRat.mul D (QRat.mul V V)) (QRat.mul A A) (QRat.mul B B)
    have midEq : QRat.eq (QRat.mul (QRat.mul D (QRat.mul B B)) (QRat.mul V V))
                         (QRat.mul (QRat.mul D (QRat.mul V V)) (QRat.mul B B)) :=
      QRat.eq_trans (QRat.mul_assoc D (QRat.mul B B) (QRat.mul V V))
        (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl D) (QRat.mul_comm (QRat.mul B B) (QRat.mul V V)))
          (QRat.eq_symm (QRat.mul_assoc D (QRat.mul V V) (QRat.mul B B))))
    have t3 := QRat.eq_trans (QRat.add_congr t1 t2)
      (QRat.eq_trans (QRat.add_congr (QRat.sub_congr (QRat.eq_refl _) midEq) (QRat.eq_refl _))
        (qrat_sub_cancel_mid _ _ _))
    exact QRat.eq_trans t3
      (QRat.sub_congr (QRat.eq_symm (qrat_mul_mul_mul_comm U V U V))
        (QRat.eq_symm (qrat_mul_mul_mul_comm A B A B)))
  have hsq : QRat.lt (QRat.mul (QRat.mul A B) (QRat.mul A B))
                     (QRat.mul (QRat.mul U V) (QRat.mul U V)) :=
    (QRat.lt_iff_pos_sub _ _).mpr (QRat.pos_congr hid hsum)
  exact QRat.lt_of_sq_lt_sq (natLe_of_lt (QRat.mul_pos hU hV)) hsq

theorem sq_add_bound_lt (d : Nat) {p1 q1 p2 q2 : QRat}
    (_ : QRat.nonneg p1) (hq1 : QRat.nonneg q1)
    (_ : QRat.nonneg p2) (hq2 : QRat.nonneg q2)
    (h1 : QRat.le (QRat.mul p1 p1) (QRat.mul (QRat.ofNat d) (QRat.mul q1 q1)))
    (h2 : QRat.lt (QRat.mul p2 p2) (QRat.mul (QRat.ofNat d) (QRat.mul q2 q2))) :
    QRat.lt (QRat.mul (QRat.add p1 p2) (QRat.add p1 p2))
            (QRat.mul (QRat.ofNat d) (QRat.mul (QRat.add q1 q2) (QRat.add q1 q2))) := by
  let D := QRat.ofNat d
  have hcross_sq : QRat.le (QRat.mul (QRat.mul p1 p2) (QRat.mul p1 p2))
                           (QRat.mul (QRat.mul D (QRat.mul q1 q2)) (QRat.mul D (QRat.mul q1 q2))) := by
    have m1 : QRat.le (QRat.mul (QRat.mul p1 p1) (QRat.mul p2 p2))
                      (QRat.mul (QRat.mul D (QRat.mul q1 q1)) (QRat.mul p2 p2)) :=
      QRat.mul_le_mul_of_nonneg_right (QRat.sq_nonneg p2) h1
    have m2 : QRat.le (QRat.mul (QRat.mul D (QRat.mul q1 q1)) (QRat.mul p2 p2))
                      (QRat.mul (QRat.mul D (QRat.mul q1 q1)) (QRat.mul D (QRat.mul q2 q2))) :=
      QRat.le_congr (QRat.mul_comm _ _) (QRat.mul_comm _ _)
        (QRat.mul_le_mul_of_nonneg_right
          (QRat.mul_nonneg (QRat.ofNat_nonneg d) (QRat.sq_nonneg q1)) (QRat.le_of_lt h2))
    have eL := qrat_mul_mul_mul_comm p1 p2 p1 p2
    have eR : QRat.eq (QRat.mul (QRat.mul D (QRat.mul q1 q1)) (QRat.mul D (QRat.mul q2 q2)))
                      (QRat.mul (QRat.mul D (QRat.mul q1 q2)) (QRat.mul D (QRat.mul q1 q2))) :=
      QRat.eq_trans (qrat_mul_mul_mul_comm D (QRat.mul q1 q1) D (QRat.mul q2 q2))
        (QRat.eq_trans
          (QRat.mul_congr (QRat.eq_refl _) (QRat.eq_symm (qrat_mul_mul_mul_comm q1 q2 q1 q2)))
          (QRat.eq_symm (qrat_mul_mul_mul_comm D (QRat.mul q1 q2) D (QRat.mul q1 q2))))
    exact QRat.le_congr (QRat.eq_symm eL) eR (QRat.le_trans m1 m2)
  have hcross : QRat.le (QRat.mul p1 p2) (QRat.mul D (QRat.mul q1 q2)) :=
    QRat.le_of_sq_le (QRat.mul_nonneg (QRat.ofNat_nonneg d) (QRat.mul_nonneg hq1 hq2)) hcross_sq
  have h2cross : QRat.le (QRat.mul (QRat.ofNat 2) (QRat.mul p1 p2))
                         (QRat.mul (QRat.ofNat 2) (QRat.mul D (QRat.mul q1 q2))) :=
    QRat.le_congr (QRat.mul_comm _ _) (QRat.mul_comm _ _)
      (QRat.mul_le_mul_of_nonneg_right (QRat.ofNat_nonneg 2) hcross)
  have hpart : QRat.le (QRat.add (QRat.mul p1 p1) (QRat.mul (QRat.ofNat 2) (QRat.mul p1 p2)))
                       (QRat.add (QRat.mul D (QRat.mul q1 q1))
                                 (QRat.mul (QRat.ofNat 2) (QRat.mul D (QRat.mul q1 q2)))) :=
    QRat.le_trans (QRat.add_le_add_right _ h1) (QRat.add_le_add_left _ h2cross)
  have htot : QRat.lt
      (QRat.add (QRat.add (QRat.mul p1 p1) (QRat.mul (QRat.ofNat 2) (QRat.mul p1 p2))) (QRat.mul p2 p2))
      (QRat.add (QRat.add (QRat.mul D (QRat.mul q1 q1))
                          (QRat.mul (QRat.ofNat 2) (QRat.mul D (QRat.mul q1 q2))))
                (QRat.mul D (QRat.mul q2 q2))) :=
    QRat.lt_of_le_of_lt (QRat.add_le_add_right _ hpart) (QRat.add_lt_add_left _ h2)
  have eR : QRat.eq
      (QRat.add (QRat.add (QRat.mul D (QRat.mul q1 q1))
                          (QRat.mul (QRat.ofNat 2) (QRat.mul D (QRat.mul q1 q2))))
                (QRat.mul D (QRat.mul q2 q2)))
      (QRat.mul D (QRat.mul (QRat.add q1 q2) (QRat.add q1 q2))) := by
    have s1 := QRat.mul_congr (QRat.eq_refl D) (qrat_sq_add q1 q2)
    have s2 := QRat.mul_add D (QRat.add (QRat.mul q1 q1) (QRat.mul (QRat.ofNat 2) (QRat.mul q1 q2))) (QRat.mul q2 q2)
    have s3 := QRat.add_congr
      (QRat.mul_add D (QRat.mul q1 q1) (QRat.mul (QRat.ofNat 2) (QRat.mul q1 q2)))
      (QRat.eq_refl (QRat.mul D (QRat.mul q2 q2)))
    have s4 := QRat.add_congr
      (QRat.add_congr (QRat.eq_refl (QRat.mul D (QRat.mul q1 q1)))
        (qrat_mul_left_comm D (QRat.ofNat 2) (QRat.mul q1 q2)))
      (QRat.eq_refl (QRat.mul D (QRat.mul q2 q2)))
    exact QRat.eq_symm (QRat.eq_trans s1 (QRat.eq_trans s2 (QRat.eq_trans s3 s4)))
  exact QRat.lt_congr (QRat.eq_symm (qrat_sq_add p1 p2)) eR htot

theorem sq_add_bound_gt (d : Nat) {p1 q1 p2 q2 : QRat}
    (hp1 : QRat.nonneg p1) (_ : QRat.nonneg q1)
    (hp2 : QRat.nonneg p2) (_ : QRat.nonneg q2)
    (h1 : QRat.le (QRat.mul (QRat.ofNat d) (QRat.mul q1 q1)) (QRat.mul p1 p1))
    (h2 : QRat.lt (QRat.mul (QRat.ofNat d) (QRat.mul q2 q2)) (QRat.mul p2 p2)) :
    QRat.lt (QRat.mul (QRat.ofNat d) (QRat.mul (QRat.add q1 q2) (QRat.add q1 q2)))
            (QRat.mul (QRat.add p1 p2) (QRat.add p1 p2)) := by
  let D := QRat.ofNat d
  have hcross_sq : QRat.le (QRat.mul (QRat.mul D (QRat.mul q1 q2)) (QRat.mul D (QRat.mul q1 q2)))
                           (QRat.mul (QRat.mul p1 p2) (QRat.mul p1 p2)) := by
    have m1 : QRat.le (QRat.mul (QRat.mul D (QRat.mul q1 q1)) (QRat.mul D (QRat.mul q2 q2)))
                      (QRat.mul (QRat.mul p1 p1) (QRat.mul D (QRat.mul q2 q2))) :=
      QRat.mul_le_mul_of_nonneg_right
        (QRat.mul_nonneg (QRat.ofNat_nonneg d) (QRat.sq_nonneg q2)) h1
    have m2 : QRat.le (QRat.mul (QRat.mul p1 p1) (QRat.mul D (QRat.mul q2 q2)))
                      (QRat.mul (QRat.mul p1 p1) (QRat.mul p2 p2)) :=
      QRat.le_congr (QRat.mul_comm _ _) (QRat.mul_comm _ _)
        (QRat.mul_le_mul_of_nonneg_right (QRat.sq_nonneg p1) (QRat.le_of_lt h2))
    have eL : QRat.eq (QRat.mul (QRat.mul D (QRat.mul q1 q1)) (QRat.mul D (QRat.mul q2 q2)))
                      (QRat.mul (QRat.mul D (QRat.mul q1 q2)) (QRat.mul D (QRat.mul q1 q2))) :=
      QRat.eq_trans (qrat_mul_mul_mul_comm D (QRat.mul q1 q1) D (QRat.mul q2 q2))
        (QRat.eq_trans
          (QRat.mul_congr (QRat.eq_refl _) (QRat.eq_symm (qrat_mul_mul_mul_comm q1 q2 q1 q2)))
          (QRat.eq_symm (qrat_mul_mul_mul_comm D (QRat.mul q1 q2) D (QRat.mul q1 q2))))
    have eR := qrat_mul_mul_mul_comm p1 p2 p1 p2
    exact QRat.le_congr eL (QRat.eq_symm eR) (QRat.le_trans m1 m2)
  have hcross : QRat.le (QRat.mul D (QRat.mul q1 q2)) (QRat.mul p1 p2) :=
    QRat.le_of_sq_le (QRat.mul_nonneg hp1 hp2) hcross_sq
  have h2cross : QRat.le (QRat.mul (QRat.ofNat 2) (QRat.mul D (QRat.mul q1 q2)))
                         (QRat.mul (QRat.ofNat 2) (QRat.mul p1 p2)) :=
    QRat.le_congr (QRat.mul_comm _ _) (QRat.mul_comm _ _)
      (QRat.mul_le_mul_of_nonneg_right (QRat.ofNat_nonneg 2) hcross)
  have hpart : QRat.le (QRat.add (QRat.mul D (QRat.mul q1 q1))
                                 (QRat.mul (QRat.ofNat 2) (QRat.mul D (QRat.mul q1 q2))))
                       (QRat.add (QRat.mul p1 p1) (QRat.mul (QRat.ofNat 2) (QRat.mul p1 p2))) :=
    QRat.le_trans (QRat.add_le_add_right _ h1) (QRat.add_le_add_left _ h2cross)
  have htot : QRat.lt
      (QRat.add (QRat.add (QRat.mul D (QRat.mul q1 q1))
                          (QRat.mul (QRat.ofNat 2) (QRat.mul D (QRat.mul q1 q2))))
                (QRat.mul D (QRat.mul q2 q2)))
      (QRat.add (QRat.add (QRat.mul p1 p1) (QRat.mul (QRat.ofNat 2) (QRat.mul p1 p2))) (QRat.mul p2 p2)) :=
    QRat.lt_of_le_of_lt (QRat.add_le_add_right _ hpart) (QRat.add_lt_add_left _ h2)
  have eL : QRat.eq
      (QRat.add (QRat.add (QRat.mul D (QRat.mul q1 q1))
                          (QRat.mul (QRat.ofNat 2) (QRat.mul D (QRat.mul q1 q2))))
                (QRat.mul D (QRat.mul q2 q2)))
      (QRat.mul D (QRat.mul (QRat.add q1 q2) (QRat.add q1 q2))) := by
    have s1 := QRat.mul_congr (QRat.eq_refl D) (qrat_sq_add q1 q2)
    have s2 := QRat.mul_add D (QRat.add (QRat.mul q1 q1) (QRat.mul (QRat.ofNat 2) (QRat.mul q1 q2))) (QRat.mul q2 q2)
    have s3 := QRat.add_congr
      (QRat.mul_add D (QRat.mul q1 q1) (QRat.mul (QRat.ofNat 2) (QRat.mul q1 q2)))
      (QRat.eq_refl (QRat.mul D (QRat.mul q2 q2)))
    have s4 := QRat.add_congr
      (QRat.add_congr (QRat.eq_refl (QRat.mul D (QRat.mul q1 q1)))
        (qrat_mul_left_comm D (QRat.ofNat 2) (QRat.mul q1 q2)))
      (QRat.eq_refl (QRat.mul D (QRat.mul q2 q2)))
    exact QRat.eq_symm (QRat.eq_trans s1 (QRat.eq_trans s2 (QRat.eq_trans s3 s4)))
  exact QRat.lt_congr eL (QRat.eq_symm (qrat_sq_add p1 p2)) htot

theorem pos_add_nonneg_left {d : Nat} (hd : NoRatSqrt d) {x y : QPair}
    (hxa : QRat.nonneg x.a) (hxb : QRat.nonneg x.b) (hy : Pos d y) :
    Pos d (add x y) := by
  let D := QRat.ofNat d
  have hd_pos : QRat.pos D := (QRat.ofNat_pos_iff d).mpr (noRatSqrt_pos hd)
  match hy with
  | Or.inl ⟨hya, hyb, hyab⟩ =>
    have ha : QRat.nonneg (QRat.add x.a y.a) :=
      QRat.nonneg_congr (QRat.eq_refl _)
        (match QRat.trichotomy QRat.zero x.a with
        | Or.inl hxp => natLe_of_lt (QRat.pos_add_nonneg ((QRat.pos_iff_zero_lt x.a).mpr hxp) hya)
        | Or.inr (Or.inl hx0) =>
          QRat.nonneg_congr (QRat.eq_symm (QRat.eq_trans (QRat.add_congr (QRat.eq_symm hx0) (QRat.eq_refl y.a)) (QRat.zero_add y.a))) hya
        | Or.inr (Or.inr hxn) => False.elim (QRat.not_le_of_lt hxn ((QRat.nonneg_iff_zero_le x.a).mp hxa)))
    have hb : QRat.nonneg (QRat.add x.b y.b) :=
      match QRat.trichotomy QRat.zero x.b with
      | Or.inl hxp => natLe_of_lt (QRat.pos_add_nonneg ((QRat.pos_iff_zero_lt x.b).mpr hxp) hyb)
      | Or.inr (Or.inl hx0) =>
        QRat.nonneg_congr (QRat.eq_symm (QRat.eq_trans (QRat.add_congr (QRat.eq_symm hx0) (QRat.eq_refl y.b)) (QRat.zero_add y.b))) hyb
      | Or.inr (Or.inr hxn) => False.elim (QRat.not_le_of_lt hxn ((QRat.nonneg_iff_zero_le x.b).mp hxb))
    exact Or.inl ⟨ha, hb,
      match hyab with
      | Or.inl hpa => Or.inl (QRat.pos_congr (QRat.add_comm y.a x.a) (QRat.pos_add_nonneg hpa hxa))
      | Or.inr hpb => Or.inr (QRat.pos_congr (QRat.add_comm y.b x.b) (QRat.pos_add_nonneg hpb hxb))⟩
  | Or.inr (Or.inl ⟨hya, hyb, hdom⟩) =>
    have hpa : QRat.pos (QRat.add x.a y.a) :=
      QRat.pos_congr (QRat.add_comm y.a x.a) (QRat.pos_add_nonneg hya hxa)
    match QRat.trichotomy (QRat.add x.b y.b) QRat.zero with
    | Or.inr (Or.inl hb0) =>
      exact Or.inl ⟨natLe_of_lt hpa, QRat.nonneg_congr (QRat.eq_symm hb0) (natLe_refl 0), Or.inl hpa⟩
    | Or.inr (Or.inr hbgt) =>
      exact Or.inl ⟨natLe_of_lt hpa, natLe_of_lt ((QRat.pos_iff_zero_lt _).mpr hbgt), Or.inl hpa⟩
    | Or.inl hblt =>
      have hnb1 : QRat.pos (QRat.neg (QRat.add x.b y.b)) := (QRat.neg_pos_iff _).mpr hblt
      have hnb_le : QRat.le (QRat.neg (QRat.add x.b y.b)) (QRat.neg y.b) := by
        have h1 : QRat.le y.b (QRat.add x.b y.b) :=
          QRat.le_congr (QRat.zero_add y.b) (QRat.eq_refl _)
            (QRat.add_le_add_right y.b ((QRat.nonneg_iff_zero_le x.b).mp hxb))
        have h2 : QRat.le (QRat.neg (QRat.add x.b y.b)) (QRat.neg y.b) :=
          match QRat.trichotomy y.b (QRat.add x.b y.b) with
          | Or.inl hlt => QRat.le_of_lt ((QRat.neg_lt_neg_iff y.b (QRat.add x.b y.b)).mpr hlt)
          | Or.inr (Or.inl heq) => QRat.le_of_eq (QRat.neg_congr (QRat.eq_symm heq))
          | Or.inr (Or.inr hgt) => False.elim (QRat.not_le_of_lt hgt h1)
        exact h2
      have hsqb : QRat.le (QRat.mul (QRat.add x.b y.b) (QRat.add x.b y.b)) (QRat.mul y.b y.b) :=
        QRat.le_congr (qrat_neg_mul_neg _ _) (qrat_neg_mul_neg _ _)
          (QRat.sq_le_sq_of_nonneg (natLe_of_lt hnb1) hnb_le)
      have hya_le : QRat.le y.a (QRat.add x.a y.a) :=
        QRat.le_congr (QRat.zero_add y.a) (QRat.eq_refl _)
          (QRat.add_le_add_right y.a ((QRat.nonneg_iff_zero_le x.a).mp hxa))
      have hsqa : QRat.le (QRat.mul y.a y.a) (QRat.mul (QRat.add x.a y.a) (QRat.add x.a y.a)) :=
        QRat.sq_le_sq_of_nonneg (natLe_of_lt hya) hya_le
      have hdb : QRat.le (QRat.mul D (QRat.mul (QRat.add x.b y.b) (QRat.add x.b y.b)))
                         (QRat.mul D (QRat.mul y.b y.b)) :=
        QRat.le_congr (QRat.mul_comm _ _) (QRat.mul_comm _ _)
          (QRat.mul_le_mul_of_nonneg_right (QRat.ofNat_nonneg d) hsqb)
      exact Or.inr (Or.inl ⟨hpa, hblt, QRat.lt_of_le_of_lt hdb (QRat.lt_of_lt_of_le hdom hsqa)⟩)
  | Or.inr (Or.inr ⟨hya, hyb, hdom⟩) =>
    have hpb : QRat.pos (QRat.add x.b y.b) :=
      QRat.pos_congr (QRat.add_comm y.b x.b) (QRat.pos_add_nonneg hyb hxb)
    match QRat.trichotomy (QRat.add x.a y.a) QRat.zero with
    | Or.inr (Or.inl ha0) =>
      exact Or.inl ⟨QRat.nonneg_congr (QRat.eq_symm ha0) (natLe_refl 0), natLe_of_lt hpb, Or.inr hpb⟩
    | Or.inr (Or.inr hagt) =>
      exact Or.inl ⟨natLe_of_lt ((QRat.pos_iff_zero_lt _).mpr hagt), natLe_of_lt hpb, Or.inr hpb⟩
    | Or.inl halt =>
      have hna1 : QRat.pos (QRat.neg (QRat.add x.a y.a)) := (QRat.neg_pos_iff _).mpr halt
      have hna_le : QRat.le (QRat.neg (QRat.add x.a y.a)) (QRat.neg y.a) := by
        have h1 : QRat.le y.a (QRat.add x.a y.a) :=
          QRat.le_congr (QRat.zero_add y.a) (QRat.eq_refl _)
            (QRat.add_le_add_right y.a ((QRat.nonneg_iff_zero_le x.a).mp hxa))
        exact match QRat.trichotomy y.a (QRat.add x.a y.a) with
          | Or.inl hlt => QRat.le_of_lt ((QRat.neg_lt_neg_iff y.a (QRat.add x.a y.a)).mpr hlt)
          | Or.inr (Or.inl heq) => QRat.le_of_eq (QRat.neg_congr (QRat.eq_symm heq))
          | Or.inr (Or.inr hgt) => False.elim (QRat.not_le_of_lt hgt h1)
      have hsqa : QRat.le (QRat.mul (QRat.add x.a y.a) (QRat.add x.a y.a)) (QRat.mul y.a y.a) :=
        QRat.le_congr (qrat_neg_mul_neg _ _) (qrat_neg_mul_neg _ _)
          (QRat.sq_le_sq_of_nonneg (natLe_of_lt hna1) hna_le)
      have hyb_le : QRat.le y.b (QRat.add x.b y.b) :=
        QRat.le_congr (QRat.zero_add y.b) (QRat.eq_refl _)
          (QRat.add_le_add_right y.b ((QRat.nonneg_iff_zero_le x.b).mp hxb))
      have hsqb : QRat.le (QRat.mul y.b y.b) (QRat.mul (QRat.add x.b y.b) (QRat.add x.b y.b)) :=
        QRat.sq_le_sq_of_nonneg (natLe_of_lt hyb) hyb_le
      have hdb : QRat.le (QRat.mul D (QRat.mul y.b y.b))
                         (QRat.mul D (QRat.mul (QRat.add x.b y.b) (QRat.add x.b y.b))) :=
        QRat.le_congr (QRat.mul_comm _ _) (QRat.mul_comm _ _)
          (QRat.mul_le_mul_of_nonneg_right (QRat.ofNat_nonneg d) hsqb)
      exact Or.inr (Or.inr ⟨halt, hpb, QRat.lt_of_le_of_lt hsqa (QRat.lt_of_lt_of_le hdom hdb)⟩)

theorem pos_add_mixed {d : Nat} (_ : NoRatSqrt d) {U B A V : QRat}
    (hU : QRat.pos U) (hB : QRat.pos B) (hA : QRat.pos A) (hV : QRat.pos V)
    (h1 : QRat.lt (QRat.mul (QRat.ofNat d) (QRat.mul B B)) (QRat.mul U U))
    (h2 : QRat.lt (QRat.mul A A) (QRat.mul (QRat.ofNat d) (QRat.mul V V))) :
    Pos d ⟨QRat.sub U A, QRat.sub V B⟩ := by
  let D := QRat.ofNat d
  have hUV : QRat.lt (QRat.mul A B) (QRat.mul U V) := dominance_mul_lt d hU hB hA hV h1 h2
  match QRat.trichotomy A U, QRat.trichotomy B V with
  | Or.inl hAU, Or.inl hBV =>
    have hp1 : QRat.pos (QRat.sub U A) := (QRat.lt_iff_pos_sub A U).mp hAU
    have hp2 : QRat.pos (QRat.sub V B) := (QRat.lt_iff_pos_sub B V).mp hBV
    exact Or.inl ⟨natLe_of_lt hp1, natLe_of_lt hp2, Or.inl hp1⟩
  | Or.inl hAU, Or.inr (Or.inl hBV) =>
    have hp1 : QRat.pos (QRat.sub U A) := (QRat.lt_iff_pos_sub A U).mp hAU
    have h0 : QRat.eq (QRat.sub V B) QRat.zero :=
      QRat.eq_trans (QRat.sub_congr (QRat.eq_symm hBV) (QRat.eq_refl B)) (QRat.sub_self B)
    exact Or.inl ⟨natLe_of_lt hp1, QRat.nonneg_congr (QRat.eq_symm h0) (natLe_refl 0), Or.inl hp1⟩
  | Or.inr (Or.inl hAU), Or.inl hBV =>
    have hp2 : QRat.pos (QRat.sub V B) := (QRat.lt_iff_pos_sub B V).mp hBV
    have h0 : QRat.eq (QRat.sub U A) QRat.zero :=
      QRat.eq_trans (QRat.sub_congr (QRat.eq_symm hAU) (QRat.eq_refl A)) (QRat.sub_self A)
    exact Or.inl ⟨QRat.nonneg_congr (QRat.eq_symm h0) (natLe_refl 0), natLe_of_lt hp2, Or.inr hp2⟩
  | Or.inr (Or.inl hAU), Or.inr (Or.inl hBV) =>
    have heq : QRat.eq (QRat.mul A B) (QRat.mul U V) := QRat.mul_congr hAU hBV
    exact False.elim (QRat.lt_irrefl (QRat.mul U V) (QRat.lt_congr heq (QRat.eq_refl _) hUV))
  | Or.inr (Or.inl hAU), Or.inr (Or.inr hVB) =>
    have hle : QRat.le (QRat.mul U V) (QRat.mul A B) :=
      QRat.le_of_lt (QRat.lt_congr (QRat.mul_congr hAU (QRat.eq_refl V))
        (QRat.eq_refl (QRat.mul A B)) (QRat.mul_lt_mul_of_pos_left hA hVB))
    exact False.elim (QRat.not_le_of_lt hUV hle)
  | Or.inr (Or.inr hUA), Or.inr (Or.inl hBV) =>
    have hle : QRat.le (QRat.mul U V) (QRat.mul A B) :=
      QRat.le_of_lt (QRat.lt_congr (QRat.mul_congr (QRat.eq_refl U) hBV)
        (QRat.eq_refl (QRat.mul A B)) (QRat.mul_lt_mul_of_pos_right hB hUA))
    exact False.elim (QRat.not_le_of_lt hUV hle)
  | Or.inr (Or.inr hUA), Or.inr (Or.inr hVB) =>
    have hlt : QRat.lt (QRat.mul U V) (QRat.mul A B) :=
      QRat.lt_trans (QRat.mul_lt_mul_of_pos_right hV hUA) (QRat.mul_lt_mul_of_pos_left hA hVB)
    exact False.elim (QRat.lt_irrefl (QRat.mul A B) (QRat.lt_trans hUV hlt))
  | Or.inl hAU, Or.inr (Or.inr hVB) =>
    -- U > A, B > V -> a' = U - A > 0, b' = V - B < 0, want d*(B - V)^2 < (U - A)^2
    have hpa : QRat.pos (QRat.sub U A) := (QRat.lt_iff_pos_sub A U).mp hAU
    have hpb_neg : QRat.pos (QRat.sub B V) := (QRat.lt_iff_pos_sub V B).mp hVB
    have hblt : QRat.lt (QRat.sub V B) QRat.zero :=
      (QRat.neg_pos_iff (QRat.sub V B)).mp (QRat.pos_congr (QRat.eq_symm (qrat_neg_sub V B)) hpb_neg)
    have hdom : QRat.lt (QRat.mul D (QRat.mul (QRat.sub B V) (QRat.sub B V)))
                        (QRat.mul (QRat.sub U A) (QRat.sub U A)) := by
      match QRat.trichotomy (QRat.mul D (QRat.mul (QRat.sub B V) (QRat.sub B V)))
                            (QRat.mul (QRat.sub U A) (QRat.sub U A)) with
      | Or.inl hlt => exact hlt
      | Or.inr hge =>
        have hle : QRat.le (QRat.mul (QRat.sub U A) (QRat.sub U A))
                           (QRat.mul D (QRat.mul (QRat.sub B V) (QRat.sub B V))) :=
          match hge with
          | Or.inl heq => QRat.le_of_eq (QRat.eq_symm heq)
          | Or.inr hgt => QRat.le_of_lt hgt
        have hbad := sq_add_bound_lt d (natLe_of_lt hpa) (natLe_of_lt hpb_neg)
          (natLe_of_lt hA) (natLe_of_lt hV) hle h2
        have hbad' : QRat.lt (QRat.mul U U) (QRat.mul D (QRat.mul B B)) :=
          QRat.lt_congr (QRat.mul_congr (QRat.sub_add_cancel U A) (QRat.sub_add_cancel U A))
            (QRat.mul_congr (QRat.eq_refl D) (QRat.mul_congr (QRat.sub_add_cancel B V) (QRat.sub_add_cancel B V)))
            hbad
        exact False.elim (QRat.lt_irrefl (QRat.mul U U) (QRat.lt_trans hbad' h1))
    have hdom' : QRat.lt (QRat.mul D (QRat.mul (QRat.sub V B) (QRat.sub V B)))
                         (QRat.mul (QRat.sub U A) (QRat.sub U A)) :=
      QRat.lt_congr
        (QRat.mul_congr (QRat.eq_refl D)
          (QRat.eq_trans (QRat.mul_congr (QRat.eq_symm (qrat_neg_sub V B)) (QRat.eq_symm (qrat_neg_sub V B)))
            (qrat_neg_mul_neg (QRat.sub V B) (QRat.sub V B))))
        (QRat.eq_refl _) hdom
    exact Or.inr (Or.inl ⟨hpa, hblt, hdom'⟩)
  | Or.inr (Or.inr hUA), Or.inl hBV =>
    -- A > U, V > B -> a' = U - A < 0, b' = V - B > 0, want (A - U)^2 < d*(V - B)^2
    have hpb : QRat.pos (QRat.sub V B) := (QRat.lt_iff_pos_sub B V).mp hBV
    have hpa_neg : QRat.pos (QRat.sub A U) := (QRat.lt_iff_pos_sub U A).mp hUA
    have halt : QRat.lt (QRat.sub U A) QRat.zero :=
      (QRat.neg_pos_iff (QRat.sub U A)).mp (QRat.pos_congr (QRat.eq_symm (qrat_neg_sub U A)) hpa_neg)
    have hdom : QRat.lt (QRat.mul (QRat.sub A U) (QRat.sub A U))
                        (QRat.mul D (QRat.mul (QRat.sub V B) (QRat.sub V B))) := by
      match QRat.trichotomy (QRat.mul (QRat.sub A U) (QRat.sub A U))
                            (QRat.mul D (QRat.mul (QRat.sub V B) (QRat.sub V B))) with
      | Or.inl hlt => exact hlt
      | Or.inr hge =>
        have hle : QRat.le (QRat.mul D (QRat.mul (QRat.sub V B) (QRat.sub V B)))
                           (QRat.mul (QRat.sub A U) (QRat.sub A U)) :=
          match hge with
          | Or.inl heq => QRat.le_of_eq (QRat.eq_symm heq)
          | Or.inr hgt => QRat.le_of_lt hgt
        have hbad := sq_add_bound_gt d (natLe_of_lt hpa_neg) (natLe_of_lt hpb)
          (natLe_of_lt hU) (natLe_of_lt hB) hle h1
        have hbad' : QRat.lt (QRat.mul D (QRat.mul V V)) (QRat.mul A A) :=
          QRat.lt_congr
            (QRat.mul_congr (QRat.eq_refl D) (QRat.mul_congr (QRat.sub_add_cancel V B) (QRat.sub_add_cancel V B)))
            (QRat.mul_congr (QRat.sub_add_cancel A U) (QRat.sub_add_cancel A U))
            hbad
        exact False.elim (QRat.lt_irrefl (QRat.mul A A) (QRat.lt_trans h2 hbad'))
    have hdom' : QRat.lt (QRat.mul (QRat.sub U A) (QRat.sub U A))
                         (QRat.mul D (QRat.mul (QRat.sub V B) (QRat.sub V B))) :=
      QRat.lt_congr
        (QRat.eq_trans (QRat.mul_congr (QRat.eq_symm (qrat_neg_sub U A)) (QRat.eq_symm (qrat_neg_sub U A)))
          (qrat_neg_mul_neg (QRat.sub U A) (QRat.sub U A)))
        (QRat.eq_refl _) hdom
    exact Or.inr (Or.inr ⟨halt, hpb, hdom'⟩)

theorem pos_add {d : Nat} (hd : NoRatSqrt d) {x y : QPair} (hx : Pos d x) (hy : Pos d y) :
    Pos d (add x y) := by
  let D := QRat.ofNat d
  match hx with
  | Or.inl ⟨hxa, hxb, _⟩ => exact pos_add_nonneg_left hd hxa hxb hy
  | Or.inr (Or.inl ⟨hxa, hxb, hxdom⟩) =>
    match hy with
    | Or.inl ⟨hya, hyb, _⟩ =>
      exact pos_congr d (add_comm y x) (pos_add_nonneg_left hd hya hyb (Or.inr (Or.inl ⟨hxa, hxb, hxdom⟩)))
    | Or.inr (Or.inl ⟨hya, hyb, hydom⟩) =>
      have hpa : QRat.pos (QRat.add x.a y.a) := QRat.pos_add hxa hya
      have hnbx : QRat.pos (QRat.neg x.b) := (QRat.neg_pos_iff x.b).mpr hxb
      have hnby : QRat.pos (QRat.neg y.b) := (QRat.neg_pos_iff y.b).mpr hyb
      have hblt : QRat.lt (QRat.add x.b y.b) QRat.zero :=
        (QRat.neg_pos_iff (QRat.add x.b y.b)).mp
          (QRat.pos_congr (QRat.eq_symm (QRat.neg_add x.b y.b)) (QRat.pos_add hnbx hnby))
      have hxdom' : QRat.le (QRat.mul D (QRat.mul (QRat.neg x.b) (QRat.neg x.b))) (QRat.mul x.a x.a) :=
        QRat.le_of_lt (QRat.lt_congr (QRat.mul_congr (QRat.eq_refl D) (QRat.eq_symm (qrat_neg_mul_neg x.b x.b)))
          (QRat.eq_refl _) hxdom)
      have hydom' : QRat.lt (QRat.mul D (QRat.mul (QRat.neg y.b) (QRat.neg y.b))) (QRat.mul y.a y.a) :=
        QRat.lt_congr (QRat.mul_congr (QRat.eq_refl D) (QRat.eq_symm (qrat_neg_mul_neg y.b y.b)))
          (QRat.eq_refl _) hydom
      have hdom := sq_add_bound_gt d (natLe_of_lt hxa) (natLe_of_lt hnbx)
        (natLe_of_lt hya) (natLe_of_lt hnby) hxdom' hydom'
      have hdom' : QRat.lt (QRat.mul D (QRat.mul (QRat.add x.b y.b) (QRat.add x.b y.b)))
                           (QRat.mul (QRat.add x.a y.a) (QRat.add x.a y.a)) :=
        QRat.lt_congr
          (QRat.mul_congr (QRat.eq_refl D)
            (QRat.eq_trans (QRat.mul_congr (QRat.eq_symm (QRat.neg_add x.b y.b)) (QRat.eq_symm (QRat.neg_add x.b y.b)))
              (qrat_neg_mul_neg (QRat.add x.b y.b) (QRat.add x.b y.b))))
          (QRat.eq_refl _) hdom
      exact Or.inr (Or.inl ⟨hpa, hblt, hdom'⟩)
    | Or.inr (Or.inr ⟨hya, hyb, hydom⟩) =>
      have hB : QRat.pos (QRat.neg x.b) := (QRat.neg_pos_iff x.b).mpr hxb
      have hA : QRat.pos (QRat.neg y.a) := (QRat.neg_pos_iff y.a).mpr hya
      have h1 : QRat.lt (QRat.mul D (QRat.mul (QRat.neg x.b) (QRat.neg x.b))) (QRat.mul x.a x.a) :=
        QRat.lt_congr (QRat.mul_congr (QRat.eq_refl D) (QRat.eq_symm (qrat_neg_mul_neg x.b x.b)))
          (QRat.eq_refl _) hxdom
      have h2 : QRat.lt (QRat.mul (QRat.neg y.a) (QRat.neg y.a)) (QRat.mul D (QRat.mul y.b y.b)) :=
        QRat.lt_congr (QRat.eq_symm (qrat_neg_mul_neg y.a y.a)) (QRat.eq_refl _) hydom
      have hm := pos_add_mixed hd hxa hB hA hyb h1 h2
      have heq : eq ⟨QRat.sub x.a (QRat.neg y.a), QRat.sub y.b (QRat.neg x.b)⟩ (add x y) :=
        ⟨QRat.eq_refl _, QRat.add_comm y.b x.b⟩
      exact pos_congr d heq hm
  | Or.inr (Or.inr ⟨hxa, hxb, hxdom⟩) =>
    match hy with
    | Or.inl ⟨hya, hyb, _⟩ =>
      exact pos_congr d (add_comm y x) (pos_add_nonneg_left hd hya hyb (Or.inr (Or.inr ⟨hxa, hxb, hxdom⟩)))
    | Or.inr (Or.inl ⟨hya, hyb, hydom⟩) =>
      have hB : QRat.pos (QRat.neg y.b) := (QRat.neg_pos_iff y.b).mpr hyb
      have hA : QRat.pos (QRat.neg x.a) := (QRat.neg_pos_iff x.a).mpr hxa
      have h1 : QRat.lt (QRat.mul D (QRat.mul (QRat.neg y.b) (QRat.neg y.b))) (QRat.mul y.a y.a) :=
        QRat.lt_congr (QRat.mul_congr (QRat.eq_refl D) (QRat.eq_symm (qrat_neg_mul_neg y.b y.b)))
          (QRat.eq_refl _) hydom
      have h2 : QRat.lt (QRat.mul (QRat.neg x.a) (QRat.neg x.a)) (QRat.mul D (QRat.mul x.b x.b)) :=
        QRat.lt_congr (QRat.eq_symm (qrat_neg_mul_neg x.a x.a)) (QRat.eq_refl _) hxdom
      have hm := pos_add_mixed hd hya hB hA hxb h1 h2
      have heq : eq ⟨QRat.sub y.a (QRat.neg x.a), QRat.sub x.b (QRat.neg y.b)⟩ (add x y) :=
        ⟨QRat.add_comm y.a x.a, QRat.eq_refl _⟩
      exact pos_congr d heq hm
    | Or.inr (Or.inr ⟨hya, hyb, hydom⟩) =>
      have hpb : QRat.pos (QRat.add x.b y.b) := QRat.pos_add hxb hyb
      have hnax : QRat.pos (QRat.neg x.a) := (QRat.neg_pos_iff x.a).mpr hxa
      have hnay : QRat.pos (QRat.neg y.a) := (QRat.neg_pos_iff y.a).mpr hya
      have halt : QRat.lt (QRat.add x.a y.a) QRat.zero :=
        (QRat.neg_pos_iff (QRat.add x.a y.a)).mp
          (QRat.pos_congr (QRat.eq_symm (QRat.neg_add x.a y.a)) (QRat.pos_add hnax hnay))
      have hxdom' : QRat.le (QRat.mul (QRat.neg x.a) (QRat.neg x.a)) (QRat.mul D (QRat.mul x.b x.b)) :=
        QRat.le_of_lt (QRat.lt_congr (QRat.eq_symm (qrat_neg_mul_neg x.a x.a)) (QRat.eq_refl _) hxdom)
      have hydom' : QRat.lt (QRat.mul (QRat.neg y.a) (QRat.neg y.a)) (QRat.mul D (QRat.mul y.b y.b)) :=
        QRat.lt_congr (QRat.eq_symm (qrat_neg_mul_neg y.a y.a)) (QRat.eq_refl _) hydom
      have hdom := sq_add_bound_lt d (natLe_of_lt hnax) (natLe_of_lt hxb)
        (natLe_of_lt hnay) (natLe_of_lt hyb) hxdom' hydom'
      have hdom' : QRat.lt (QRat.mul (QRat.add x.a y.a) (QRat.add x.a y.a))
                           (QRat.mul D (QRat.mul (QRat.add x.b y.b) (QRat.add x.b y.b))) :=
        QRat.lt_congr
          (QRat.eq_trans (QRat.mul_congr (QRat.eq_symm (QRat.neg_add x.a y.a)) (QRat.eq_symm (QRat.neg_add x.a y.a)))
            (qrat_neg_mul_neg (QRat.add x.a y.a) (QRat.add x.a y.a)))
          (QRat.eq_refl _) hdom
      exact Or.inr (Or.inr ⟨halt, hpb, hdom'⟩)

theorem pos_neg_false {d : Nat} (hd : NoRatSqrt d) {x : QPair} (hp : Pos d x) (hn : Pos d (neg x)) :
    False :=
  pos_not_zero d (add x (neg x)) (pos_add hd hp hn) (add_neg_self x)

theorem lt_irrefl (d : Nat) (x : QPair) : ¬ lt d x x :=
  fun h => pos_not_zero d (sub x x) h (sub_self x)

theorem trichotomy {d : Nat} (hd : NoRatSqrt d) (x y : QPair) :
    lt d x y ∨ eq x y ∨ lt d y x := by
  match pos_trichotomy hd (sub y x) with
  | Or.inl hp => exact Or.inl hp
  | Or.inr (Or.inl h0) =>
    have hxy : eq y x :=
      eq_trans (eq_symm ⟨QRat.sub_add_cancel y.a x.a, QRat.sub_add_cancel y.b x.b⟩)
        (eq_trans (add_congr h0 (eq_refl x)) (zero_add x))
    exact Or.inr (Or.inl (eq_symm hxy))
  | Or.inr (Or.inr hn) =>
    have heq : eq (neg (sub y x)) (sub x y) :=
      ⟨qrat_neg_sub y.a x.a, qrat_neg_sub y.b x.b⟩
    exact Or.inr (Or.inr (pos_congr d heq hn))

theorem lt_trans {d : Nat} (hd : NoRatSqrt d) {x y z : QPair}
    (h1 : lt d x y) (h2 : lt d y z) : lt d x z := by
  have hsum : Pos d (add (sub z y) (sub y x)) := pos_add hd h2 h1
  have heq : eq (add (sub z y) (sub y x)) (sub z x) :=
    ⟨qrat_sub_cancel_mid z.a y.a x.a, qrat_sub_cancel_mid z.b y.b x.b⟩
  exact pos_congr d heq hsum

theorem add_lt_add_left (d : Nat) (z : QPair) {x y : QPair} (h : lt d x y) :
    lt d (add z x) (add z y) := by
  have heq : eq (sub y x) (sub (add z y) (add z x)) :=
    ⟨QRat.eq_symm (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (QRat.neg_add z.a x.a))
        (QRat.eq_trans (qrat_add_add_add_comm z.a y.a (QRat.neg z.a) (QRat.neg x.a))
          (QRat.eq_trans (QRat.add_congr (QRat.add_neg_self z.a) (QRat.eq_refl _))
            (QRat.zero_add _)))),
     QRat.eq_symm (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (QRat.neg_add z.b x.b))
        (QRat.eq_trans (qrat_add_add_add_comm z.b y.b (QRat.neg z.b) (QRat.neg x.b))
          (QRat.eq_trans (QRat.add_congr (QRat.add_neg_self z.b) (QRat.eq_refl _))
            (QRat.zero_add _))))⟩
  exact pos_congr d heq h

theorem emb_lt (d : Nat) (q1 q2 : QRat) : QRat.lt q1 q2 ↔ lt d (emb q1) (emb q2) := by
  have hb0 : QRat.eq (QRat.sub QRat.zero QRat.zero) QRat.zero := QRat.sub_self QRat.zero
  constructor
  · intro h
    have hp : QRat.pos (QRat.sub q2 q1) := (QRat.lt_iff_pos_sub q1 q2).mp h
    exact Or.inl ⟨natLe_of_lt hp, QRat.nonneg_congr (QRat.eq_symm hb0) (natLe_refl 0), Or.inl hp⟩
  · intro h
    have h' : Pos d ⟨QRat.sub q2 q1, QRat.zero⟩ := pos_congr d ⟨QRat.eq_refl _, hb0⟩ h
    match h' with
    | Or.inl ⟨_, _, Or.inl hp⟩ => exact (QRat.lt_iff_pos_sub q1 q2).mpr hp
    | Or.inl ⟨_, _, Or.inr hp⟩ => exact False.elim (natLt_irrefl 0 hp)
    | Or.inr (Or.inl ⟨_, hblt, _⟩) => exact False.elim (QRat.lt_irrefl QRat.zero hblt)
    | Or.inr (Or.inr ⟨_, hpb, _⟩) => exact False.elim (natLt_irrefl 0 hpb)

theorem pos_scale (d : Nat) {q : QRat} (hq : QRat.pos q) {y : QPair} (hy : Pos d y) :
    Pos d (mul d (emb q) y) := by
  have heq : eq (mul d (emb q) y) ⟨QRat.mul q y.a, QRat.mul q y.b⟩ :=
    ⟨QRat.eq_trans (QRat.add_congr (QRat.eq_refl _)
        (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl _) (QRat.zero_mul y.b)) (QRat.mul_zero _)))
        (QRat.add_zero _),
     QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (QRat.zero_mul y.a)) (QRat.add_zero _)⟩
  have hq2 : QRat.pos (QRat.mul q q) := QRat.mul_pos hq hq
  refine pos_congr d (eq_symm heq) ?_
  match hy with
  | Or.inl ⟨ha, hb, hab⟩ =>
    exact Or.inl ⟨QRat.mul_nonneg (natLe_of_lt hq) ha, QRat.mul_nonneg (natLe_of_lt hq) hb,
      match hab with
      | Or.inl hpa => Or.inl (QRat.mul_pos hq hpa)
      | Or.inr hpb => Or.inr (QRat.mul_pos hq hpb)⟩
  | Or.inr (Or.inl ⟨ha, hb, hdom⟩) =>
    have hblt : QRat.lt (QRat.mul q y.b) QRat.zero :=
      QRat.lt_congr (QRat.eq_refl _) (QRat.mul_zero q) (QRat.mul_lt_mul_of_pos_left hq hb)
    have hdom' : QRat.lt (QRat.mul (QRat.ofNat d) (QRat.mul (QRat.mul q y.b) (QRat.mul q y.b)))
                         (QRat.mul (QRat.mul q y.a) (QRat.mul q y.a)) := by
      have s := QRat.mul_lt_mul_of_pos_left hq2 hdom
      have eL := QRat.eq_trans (qrat_mul_left_comm (QRat.mul q q) (QRat.ofNat d) (QRat.mul y.b y.b))
        (QRat.mul_congr (QRat.eq_refl _) (QRat.eq_symm (qrat_mul_mul_mul_comm q y.b q y.b)))
      have eR := QRat.eq_symm (qrat_mul_mul_mul_comm q y.a q y.a)
      exact QRat.lt_congr eL eR s
    exact Or.inr (Or.inl ⟨QRat.mul_pos hq ha, hblt, hdom'⟩)
  | Or.inr (Or.inr ⟨ha, hb, hdom⟩) =>
    have halt : QRat.lt (QRat.mul q y.a) QRat.zero :=
      QRat.lt_congr (QRat.eq_refl _) (QRat.mul_zero q) (QRat.mul_lt_mul_of_pos_left hq ha)
    have hdom' : QRat.lt (QRat.mul (QRat.mul q y.a) (QRat.mul q y.a))
                         (QRat.mul (QRat.ofNat d) (QRat.mul (QRat.mul q y.b) (QRat.mul q y.b))) := by
      have s := QRat.mul_lt_mul_of_pos_left hq2 hdom
      have eL := QRat.eq_symm (qrat_mul_mul_mul_comm q y.a q y.a)
      have eR := QRat.eq_trans (qrat_mul_left_comm (QRat.mul q q) (QRat.ofNat d) (QRat.mul y.b y.b))
        (QRat.mul_congr (QRat.eq_refl _) (QRat.eq_symm (qrat_mul_mul_mul_comm q y.b q y.b)))
      exact QRat.lt_congr eL eR s
    exact Or.inr (Or.inr ⟨halt, QRat.mul_pos hq hb, hdom'⟩)

theorem pos_s_mul {d : Nat} (hd : NoRatSqrt d) {y : QPair} (hy : Pos d y) :
    Pos d (mul d s y) := by
  let D := QRat.ofNat d
  have hD : QRat.pos D := (QRat.ofNat_pos_iff d).mpr (noRatSqrt_pos hd)
  have heq : eq (mul d s y) ⟨QRat.mul D y.b, y.a⟩ :=
    ⟨QRat.eq_trans (QRat.add_congr (QRat.zero_mul y.a)
        (QRat.mul_congr (QRat.eq_refl D) (QRat.one_mul y.b))) (QRat.zero_add _),
     QRat.eq_trans (QRat.add_congr (QRat.zero_mul y.b) (QRat.one_mul y.a)) (QRat.zero_add _)⟩
  refine pos_congr d (eq_symm heq) ?_
  match hy with
  | Or.inl ⟨ha, hb, hab⟩ =>
    exact Or.inl ⟨QRat.mul_nonneg (natLe_of_lt hD) hb, ha,
      match hab with
      | Or.inl hpa => Or.inr hpa
      | Or.inr hpb => Or.inl (QRat.mul_pos hD hpb)⟩
  | Or.inr (Or.inl ⟨ha, hb, hdom⟩) =>
    have halt : QRat.lt (QRat.mul D y.b) QRat.zero :=
      QRat.lt_congr (QRat.eq_refl _) (QRat.mul_zero D) (QRat.mul_lt_mul_of_pos_left hD hb)
    have hdom' : QRat.lt (QRat.mul (QRat.mul D y.b) (QRat.mul D y.b))
                         (QRat.mul D (QRat.mul y.a y.a)) := by
      have s := QRat.mul_lt_mul_of_pos_left hD hdom
      have eL := QRat.eq_symm (QRat.eq_trans (qrat_mul_mul_mul_comm D y.b D y.b)
        (QRat.mul_assoc D D (QRat.mul y.b y.b)))
      exact QRat.lt_congr eL (QRat.eq_refl _) s
    exact Or.inr (Or.inr ⟨halt, ha, hdom'⟩)
  | Or.inr (Or.inr ⟨ha, hb, hdom⟩) =>
    have hpa : QRat.pos (QRat.mul D y.b) := QRat.mul_pos hD hb
    have hdom' : QRat.lt (QRat.mul D (QRat.mul y.a y.a))
                         (QRat.mul (QRat.mul D y.b) (QRat.mul D y.b)) := by
      have s := QRat.mul_lt_mul_of_pos_left hD hdom
      have eR := QRat.eq_symm (QRat.eq_trans (qrat_mul_mul_mul_comm D y.b D y.b)
        (QRat.mul_assoc D D (QRat.mul y.b y.b)))
      exact QRat.lt_congr (QRat.eq_refl _) eR s
    exact Or.inr (Or.inl ⟨hpa, ha, hdom'⟩)

theorem mul_neg_right (d : Nat) (x y : QPair) : eq (mul d x (neg y)) (neg (mul d x y)) := by
  constructor
  · exact QRat.eq_trans
      (QRat.add_congr (QRat.mul_neg x.a y.a)
        (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl (QRat.ofNat d)) (QRat.mul_neg x.b y.b))
          (QRat.mul_neg (QRat.ofNat d) (QRat.mul x.b y.b))))
      (QRat.eq_symm (QRat.neg_add (QRat.mul x.a y.a) (QRat.mul (QRat.ofNat d) (QRat.mul x.b y.b))))
  · exact QRat.eq_trans (QRat.add_congr (QRat.mul_neg x.a y.b) (QRat.mul_neg x.b y.a))
      (QRat.eq_symm (QRat.neg_add (QRat.mul x.a y.b) (QRat.mul x.b y.a)))

theorem decomp_pair (d : Nat) (z : QPair) : eq z (add (emb z.a) (mul d (emb z.b) s)) :=
  ⟨QRat.eq_symm (QRat.eq_trans
      (QRat.add_congr (QRat.eq_refl z.a)
        (QRat.eq_trans
          (QRat.add_congr (QRat.mul_zero z.b)
            (QRat.eq_trans
              (QRat.mul_congr (QRat.eq_refl (QRat.ofNat d)) (QRat.zero_mul QRat.one))
              (QRat.mul_zero (QRat.ofNat d))))
          (QRat.add_zero QRat.zero)))
      (QRat.add_zero z.a)),
   QRat.eq_symm (QRat.eq_trans
      (QRat.add_congr (QRat.eq_refl QRat.zero)
        (QRat.eq_trans (QRat.add_congr (QRat.mul_one z.b) (QRat.zero_mul QRat.zero))
          (QRat.add_zero z.b)))
      (QRat.zero_add z.b))⟩

theorem mul_pos_nonneg_left {d : Nat} (hd : NoRatSqrt d) {u v : QPair}
    (hua : QRat.nonneg u.a) (hub : QRat.nonneg u.b) (huab : QRat.pos u.a ∨ QRat.pos u.b)
    (hv : Pos d v) : Pos d (mul d u v) := by
  have heq : eq (mul d u v) (add (mul d (emb u.a) v) (mul d (emb u.b) (mul d s v))) :=
    eq_trans (mul_congr d (decomp_pair d u) (eq_refl v))
      (eq_trans (add_mul d (emb u.a) (mul d (emb u.b) s) v)
        (add_congr (eq_refl (mul d (emb u.a) v)) (mul_assoc d (emb u.b) s v)))
  refine pos_congr d (eq_symm heq) ?_
  match QRat.trichotomy QRat.zero u.a, QRat.trichotomy QRat.zero u.b with
  | Or.inl hpa, Or.inl hpb =>
    exact pos_add hd (pos_scale d ((QRat.pos_iff_zero_lt u.a).mpr hpa) hv)
      (pos_scale d ((QRat.pos_iff_zero_lt u.b).mpr hpb) (pos_s_mul hd hv))
  | Or.inl hpa, Or.inr (Or.inl hb0) =>
    have hb_eq : eq (emb u.b) zero := ⟨QRat.eq_symm hb0, QRat.eq_refl QRat.zero⟩
    have h0 : eq (mul d (emb u.b) (mul d s v)) zero :=
      eq_trans (mul_congr d hb_eq (eq_refl (mul d s v)))
        (zero_mul d (mul d s v))
    exact pos_congr d (eq_symm (eq_trans (add_congr (eq_refl (mul d (emb u.a) v)) h0)
      (add_zero (mul d (emb u.a) v))))
      (pos_scale d ((QRat.pos_iff_zero_lt u.a).mpr hpa) hv)
  | Or.inr (Or.inl ha0), Or.inl hpb =>
    have ha_eq : eq (emb u.a) zero := ⟨QRat.eq_symm ha0, QRat.eq_refl QRat.zero⟩
    have h0 : eq (mul d (emb u.a) v) zero :=
      eq_trans (mul_congr d ha_eq (eq_refl v))
        (zero_mul d v)
    exact pos_congr d (eq_symm (eq_trans (add_congr h0 (eq_refl (mul d (emb u.b) (mul d s v))))
      (zero_add (mul d (emb u.b) (mul d s v)))))
      (pos_scale d ((QRat.pos_iff_zero_lt u.b).mpr hpb) (pos_s_mul hd hv))
  | Or.inr (Or.inl ha0), Or.inr (Or.inl hb0) =>
    match huab with
    | Or.inl hpa =>
      exact False.elim (QRat.lt_irrefl QRat.zero
        (QRat.lt_congr (QRat.eq_refl QRat.zero) (QRat.eq_symm ha0) ((QRat.pos_iff_zero_lt u.a).mp hpa)))
    | Or.inr hpb =>
      exact False.elim (QRat.lt_irrefl QRat.zero
        (QRat.lt_congr (QRat.eq_refl QRat.zero) (QRat.eq_symm hb0) ((QRat.pos_iff_zero_lt u.b).mp hpb)))
  | Or.inr (Or.inr hna), _ =>
    exact False.elim (QRat.not_le_of_lt hna ((QRat.nonneg_iff_zero_le u.a).mp hua))
  | _, Or.inr (Or.inr hnb) =>
    exact False.elim (QRat.not_le_of_lt hnb ((QRat.nonneg_iff_zero_le u.b).mp hub))

theorem mul_pos {d : Nat} (hd : NoRatSqrt d) {x y : QPair} (hx : Pos d x) (hy : Pos d y) :
    Pos d (mul d x y) := by
  match hx with
  | Or.inl ⟨hxa, hxb, hxab⟩ => exact mul_pos_nonneg_left hd hxa hxb hxab hy
  | Or.inr (Or.inl ⟨hxa, hxb, hxdom⟩) =>
    have hnb : QRat.pos (QRat.neg x.b) := (QRat.neg_pos_iff x.b).mpr hxb
    have hnorm_pos : QRat.pos (norm d x) := (QRat.lt_iff_pos_sub _ _).mp hxdom
    have hxc : eq (mul d x (conj x)) (emb (norm d x)) :=
      ⟨QRat.add_congr (QRat.eq_refl (QRat.mul x.a x.a))
          (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl (QRat.ofNat d)) (QRat.mul_neg x.b x.b))
            (QRat.mul_neg (QRat.ofNat d) (QRat.mul x.b x.b))),
       QRat.eq_trans (QRat.add_congr (QRat.mul_neg x.a x.b) (QRat.mul_comm x.b x.a))
          (QRat.neg_add_self (QRat.mul x.a x.b))⟩
    have hprod_pos : Pos d (mul d (conj x) (mul d x y)) := by
      have heq : eq (mul d (conj x) (mul d x y)) (mul d (emb (norm d x)) y) :=
        eq_trans (eq_symm (mul_assoc d (conj x) x y))
          (mul_congr d (eq_trans (mul_comm d (conj x) x) hxc) (eq_refl y))
      exact pos_congr d (eq_symm heq) (pos_scale d hnorm_pos hy)
    match pos_trichotomy hd (mul d x y) with
    | Or.inl hp => exact hp
    | Or.inr (Or.inl h0) =>
      exact False.elim (pos_not_zero d (mul d (conj x) (mul d x y)) hprod_pos
        (eq_trans (mul_congr d (eq_refl (conj x)) h0) (mul_zero d (conj x))))
    | Or.inr (Or.inr hn) =>
      have hneg_pos : Pos d (mul d (conj x) (neg (mul d x y))) :=
        mul_pos_nonneg_left hd (natLe_of_lt hxa) (natLe_of_lt hnb) (Or.inl hxa) hn
      exact False.elim (pos_neg_false hd hprod_pos
        (pos_congr d (mul_neg_right d (conj x) (mul d x y)) hneg_pos))
  | Or.inr (Or.inr ⟨hxa, hxb, hxdom⟩) =>
    let u : QPair := neg (conj x)
    have hna : QRat.pos (QRat.neg x.a) := (QRat.neg_pos_iff x.a).mpr hxa
    have hmnorm_pos : QRat.pos (QRat.sub (QRat.mul (QRat.ofNat d) (QRat.mul x.b x.b)) (QRat.mul x.a x.a)) :=
      (QRat.lt_iff_pos_sub _ _).mp hxdom
    have hxu : eq (mul d x u) (emb (QRat.sub (QRat.mul (QRat.ofNat d) (QRat.mul x.b x.b)) (QRat.mul x.a x.a))) :=
      ⟨QRat.eq_trans (QRat.add_comm _ _) (QRat.add_congr (QRat.eq_refl _) (QRat.mul_neg x.a x.a)),
       QRat.eq_trans (QRat.add_congr (QRat.eq_refl (QRat.mul x.a x.b))
          (QRat.eq_trans (QRat.mul_neg x.b x.a) (QRat.neg_congr (QRat.mul_comm x.b x.a))))
         (QRat.add_neg_self (QRat.mul x.a x.b))⟩
    have hprod_pos : Pos d (mul d u (mul d x y)) := by
      have heq : eq (mul d u (mul d x y))
          (mul d (emb (QRat.sub (QRat.mul (QRat.ofNat d) (QRat.mul x.b x.b)) (QRat.mul x.a x.a))) y) :=
        eq_trans (eq_symm (mul_assoc d u x y))
          (mul_congr d (eq_trans (mul_comm d u x) hxu) (eq_refl y))
      exact pos_congr d (eq_symm heq) (pos_scale d hmnorm_pos hy)
    match pos_trichotomy hd (mul d x y) with
    | Or.inl hp => exact hp
    | Or.inr (Or.inl h0) =>
      exact False.elim (pos_not_zero d (mul d u (mul d x y)) hprod_pos
        (eq_trans (mul_congr d (eq_refl u) h0) (mul_zero d u)))
    | Or.inr (Or.inr hn) =>
      have hneg_pos : Pos d (mul d u (neg (mul d x y))) :=
        mul_pos_nonneg_left hd (natLe_of_lt hna) (natLe_of_lt hxb) (Or.inl hna) hn
      exact False.elim (pos_neg_false hd hprod_pos
        (pos_congr d (mul_neg_right d u (mul d x y)) hneg_pos))

/-! ## Section 5: Exact rational bisection & constructive density qp_dense (any NoRatSqrt d) -/

def bisectStep (d : Nat) (lo hi : QRat) : QRat × QRat :=
  match QRat.ltBool (QRat.mul (QRat.mid lo hi) (QRat.mid lo hi)) (QRat.ofNat d) with
  | true => (QRat.mid lo hi, hi)
  | false => (lo, QRat.mid lo hi)

theorem bisectStep_true (d : Nat) (lo hi : QRat)
    (h : QRat.ltBool (QRat.mul (QRat.mid lo hi) (QRat.mid lo hi)) (QRat.ofNat d) = true) :
    bisectStep d lo hi = (QRat.mid lo hi, hi) := by
  unfold bisectStep
  rw [h]

theorem bisectStep_false (d : Nat) (lo hi : QRat)
    (h : QRat.ltBool (QRat.mul (QRat.mid lo hi) (QRat.mid lo hi)) (QRat.ofNat d) = false) :
    bisectStep d lo hi = (lo, QRat.mid lo hi) := by
  unfold bisectStep
  rw [h]

def bisect (d : Nat) : Nat → QRat × QRat
  | 0 => (QRat.one, QRat.ofNat d)
  | n + 1 =>
    let p := bisect d n
    bisectStep d p.1 p.2

theorem bisect_invariants {d : Nat} (hd : NoRatSqrt d) :
    ∀ n : Nat,
      let lo := (bisect d n).1
      let hi := (bisect d n).2
      QRat.pos lo ∧ QRat.pos hi ∧
      QRat.lt (QRat.mul lo lo) (QRat.ofNat d) ∧
      QRat.lt (QRat.ofNat d) (QRat.mul hi hi) ∧
      QRat.eq (QRat.mul (QRat.ofNat (pow2 n)) (QRat.sub hi lo))
              (QRat.sub (QRat.ofNat d) QRat.one)
  | 0 => by
    have hd1 : NatLt 1 d := noRatSqrt_gt_one hd
    have hd0 : NatLt 0 d := noRatSqrt_pos hd
    have h1lt : QRat.lt (QRat.mul QRat.one QRat.one) (QRat.ofNat d) :=
      QRat.lt_congr (QRat.eq_symm (QRat.mul_one QRat.one)) (QRat.eq_refl (QRat.ofNat d))
        ((QRat.ofNat_lt_iff 1 d).mpr hd1)
    have hdlt : QRat.lt (QRat.ofNat d) (QRat.mul (QRat.ofNat d) (QRat.ofNat d)) := by
      have hnat : NatLt d (d * d) := by
        have h1 := nat_mul_lt_mul_right hd0 hd1
        rw [nat_one_mul] at h1
        exact h1
      exact QRat.lt_congr (QRat.eq_refl (QRat.ofNat d)) (QRat.ofNat_mul d d)
        ((QRat.ofNat_lt_iff d (d * d)).mpr hnat)
    exact ⟨nat_zero_lt_succ 0, (QRat.ofNat_pos_iff d).mpr hd0, h1lt, hdlt,
      QRat.one_mul (QRat.sub (QRat.ofNat d) QRat.one)⟩
  | n + 1 => by
    have ih := bisect_invariants hd n
    let lo := (bisect d n).1
    let hi := (bisect d n).2
    let m := QRat.mid lo hi
    have hlo_pos : QRat.pos lo := ih.1
    have hhi_pos : QRat.pos hi := ih.2.1
    have hlo2 : QRat.lt (QRat.mul lo lo) (QRat.ofNat d) := ih.2.2.1
    have hhi2 : QRat.lt (QRat.ofNat d) (QRat.mul hi hi) := ih.2.2.2.1
    have hwidth : QRat.eq (QRat.mul (QRat.ofNat (pow2 n)) (QRat.sub hi lo))
                          (QRat.sub (QRat.ofNat d) QRat.one) := ih.2.2.2.2
    have hm_pos : QRat.pos m := QRat.half_pos (QRat.pos_add hlo_pos hhi_pos)
    have htwo_sub_r : QRat.eq (QRat.mul (QRat.ofNat 2) (QRat.sub hi m)) (QRat.sub hi lo) := by
      have s1 := QRat.mul_sub (QRat.ofNat 2) hi m
      have s2 := QRat.sub_congr (qrat_two_mul hi) (QRat.two_mul_half (QRat.add lo hi))
      have s3 := QRat.eq_trans (QRat.add_congr (QRat.eq_refl (QRat.add hi hi)) (QRat.neg_add lo hi))
        (QRat.eq_trans (QRat.add_assoc hi hi (QRat.add (QRat.neg lo) (QRat.neg hi)))
          (QRat.add_congr (QRat.eq_refl hi)
            (QRat.eq_trans (qrat_add_left_comm hi (QRat.neg lo) (QRat.neg hi))
              (QRat.eq_trans (QRat.add_congr (QRat.eq_refl (QRat.neg lo)) (QRat.add_neg_self hi))
                (QRat.add_zero (QRat.neg lo))))))
      exact QRat.eq_trans s1 (QRat.eq_trans s2 s3)
    have htwo_sub_l : QRat.eq (QRat.mul (QRat.ofNat 2) (QRat.sub m lo)) (QRat.sub hi lo) := by
      have s1 := QRat.mul_sub (QRat.ofNat 2) m lo
      have s2 := QRat.sub_congr (QRat.two_mul_half (QRat.add lo hi)) (qrat_two_mul lo)
      have s3 := QRat.eq_trans (QRat.add_congr (QRat.add_comm lo hi) (QRat.neg_add lo lo))
        (QRat.eq_trans (QRat.add_assoc hi lo (QRat.add (QRat.neg lo) (QRat.neg lo)))
          (QRat.add_congr (QRat.eq_refl hi)
            (QRat.eq_trans (QRat.eq_symm (QRat.add_assoc lo (QRat.neg lo) (QRat.neg lo)))
              (QRat.eq_trans (QRat.add_congr (QRat.add_neg_self lo) (QRat.eq_refl (QRat.neg lo)))
                (QRat.zero_add (QRat.neg lo))))))
      exact QRat.eq_trans s1 (QRat.eq_trans s2 s3)
    have hpow : QRat.eq (QRat.ofNat (pow2 (n + 1))) (QRat.mul (QRat.ofNat (pow2 n)) (QRat.ofNat 2)) :=
      QRat.eq_trans (QRat.ofNat_add (pow2 n) (pow2 n))
        (QRat.eq_trans (QRat.eq_symm (qrat_two_mul (QRat.ofNat (pow2 n))))
          (QRat.mul_comm (QRat.ofNat 2) (QRat.ofNat (pow2 n))))
    show QRat.pos (bisectStep d lo hi).1 ∧ QRat.pos (bisectStep d lo hi).2 ∧
      QRat.lt (QRat.mul (bisectStep d lo hi).1 (bisectStep d lo hi).1) (QRat.ofNat d) ∧
      QRat.lt (QRat.ofNat d) (QRat.mul (bisectStep d lo hi).2 (bisectStep d lo hi).2) ∧
      QRat.eq (QRat.mul (QRat.ofNat (pow2 (n + 1))) (QRat.sub (bisectStep d lo hi).2 (bisectStep d lo hi).1))
              (QRat.sub (QRat.ofNat d) QRat.one)
    match hb : QRat.ltBool (QRat.mul m m) (QRat.ofNat d) with
    | true =>
      rw [bisectStep_true d lo hi hb]
      have hm2 : QRat.lt (QRat.mul m m) (QRat.ofNat d) := (QRat.ltBool_true_iff _ _).mp hb
      have hw' : QRat.eq (QRat.mul (QRat.ofNat (pow2 (n + 1))) (QRat.sub hi m))
                         (QRat.sub (QRat.ofNat d) QRat.one) :=
        QRat.eq_trans (QRat.mul_congr hpow (QRat.eq_refl (QRat.sub hi m)))
          (QRat.eq_trans (QRat.mul_assoc (QRat.ofNat (pow2 n)) (QRat.ofNat 2) (QRat.sub hi m))
            (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl (QRat.ofNat (pow2 n))) htwo_sub_r) hwidth))
      exact ⟨hm_pos, hhi_pos, hm2, hhi2, hw'⟩
    | false =>
      rw [bisectStep_false d lo hi hb]
      have hm2_le : QRat.le (QRat.ofNat d) (QRat.mul m m) := (QRat.ltBool_false_iff _ _).mp hb
      have hm2 : QRat.lt (QRat.ofNat d) (QRat.mul m m) :=
        match QRat.trichotomy (QRat.ofNat d) (QRat.mul m m) with
        | Or.inl hlt => hlt
        | Or.inr (Or.inl heq) => False.elim (noRatSqrt_qrat hd m (QRat.eq_symm heq))
        | Or.inr (Or.inr hgt) => False.elim (QRat.not_le_of_lt hgt hm2_le)
      have hw' : QRat.eq (QRat.mul (QRat.ofNat (pow2 (n + 1))) (QRat.sub m lo))
                         (QRat.sub (QRat.ofNat d) QRat.one) :=
        QRat.eq_trans (QRat.mul_congr hpow (QRat.eq_refl (QRat.sub m lo)))
          (QRat.eq_trans (QRat.mul_assoc (QRat.ofNat (pow2 n)) (QRat.ofNat 2) (QRat.sub m lo))
            (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl (QRat.ofNat (pow2 n))) htwo_sub_l) hwidth))
      exact ⟨hlo_pos, hm_pos, hlo2, hm2, hw'⟩

theorem bisect_width_lt {d : Nat} (hd : NoRatSqrt d) (eps : QRat) (heps : QRat.pos eps) :
    ∃ n : Nat, QRat.lt (QRat.sub (bisect d n).2 (bisect d n).1) eps := by
  let ⟨n, hn⟩ := QRat.archimedean (QRat.sub (QRat.ofNat d) QRat.one) eps heps
  refine ⟨n, ?_⟩
  have hw := (bisect_invariants hd n).2.2.2.2
  have h1 : QRat.lt (QRat.mul (QRat.ofNat (pow2 n)) (QRat.sub (bisect d n).2 (bisect d n).1))
                    (QRat.mul eps (QRat.ofNat (pow2 n))) :=
    QRat.lt_congr (QRat.eq_symm hw) (QRat.eq_refl _) hn
  have h2 : QRat.lt (QRat.mul (QRat.sub (bisect d n).2 (bisect d n).1) (QRat.ofNat (pow2 n)))
                    (QRat.mul eps (QRat.ofNat (pow2 n))) :=
    QRat.lt_congr (QRat.mul_comm _ _) (QRat.eq_refl _) h1
  exact (QRat.mul_lt_mul_of_pos_right_iff ((QRat.ofNat_pos_iff (pow2 n)).mpr (pow2_pos n))).mp h2

theorem approx_sandwich {d : Nat} (hd : NoRatSqrt d) (b eps : QRat) (heps : QRat.pos eps) :
    ∃ t : QRat, Pos d ⟨t, QRat.neg b⟩ ∧ Pos d ⟨QRat.sub eps t, b⟩ := by
  let D := QRat.ofNat d
  match QRat.trichotomy b QRat.zero with
  | Or.inr (Or.inl hb0) =>
    refine ⟨QRat.half eps, ?_, ?_⟩
    · have hhp : QRat.pos (QRat.half eps) := QRat.half_pos heps
      exact Or.inl ⟨natLe_of_lt hhp, QRat.nonneg_congr (QRat.eq_symm (QRat.neg_congr hb0)) (natLe_refl 0), Or.inl hhp⟩
    · have hsub : QRat.eq (QRat.sub eps (QRat.half eps)) (QRat.half eps) :=
        QRat.eq_trans (QRat.sub_congr (QRat.eq_symm (QRat.half_add_half eps)) (QRat.eq_refl _))
          (QRat.add_sub_cancel (QRat.half eps) (QRat.half eps))
      have hhp : QRat.pos (QRat.sub eps (QRat.half eps)) :=
        QRat.pos_congr (QRat.eq_symm hsub) (QRat.half_pos heps)
      exact Or.inl ⟨natLe_of_lt hhp, QRat.nonneg_congr (QRat.eq_symm hb0) (natLe_refl 0), Or.inl hhp⟩
  | Or.inr (Or.inr hbgt) =>
    have hpb : QRat.pos b := (QRat.pos_iff_zero_lt b).mpr hbgt
    have hbne : ¬ QRat.eq b QRat.zero :=
      fun h0 => QRat.lt_irrefl QRat.zero (QRat.lt_congr (QRat.eq_refl _) h0 hbgt)
    let delta := QRat.mul eps (QRat.inv b)
    have hdelta : QRat.pos delta := QRat.mul_pos heps (QRat.inv_pos hpb)
    let ⟨n, hn⟩ := bisect_width_lt hd delta hdelta
    let lo := (bisect d n).1
    let hi := (bisect d n).2
    have hinv := bisect_invariants hd n
    have hlo_pos : QRat.pos lo := hinv.1
    have hhi_pos : QRat.pos hi := hinv.2.1
    have hlo2 : QRat.lt (QRat.mul lo lo) D := hinv.2.2.1
    have hhi2 : QRat.lt D (QRat.mul hi hi) := hinv.2.2.2.1
    -- Take t = b * hi: t > b*sqrt(d), and eps - t + b*sqrt(d) = (eps - b*hi) + b*sqrt(d) > b*(lo - hi + delta) > 0!
    let t := QRat.mul b hi
    refine ⟨t, ?_, ?_⟩
    · have ht_pos : QRat.pos t := QRat.mul_pos hpb hhi_pos
      have hnb_lt : QRat.lt (QRat.neg b) QRat.zero := (QRat.neg_lt_neg_iff QRat.zero b).mpr hbgt
      have hdom : QRat.lt (QRat.mul D (QRat.mul (QRat.neg b) (QRat.neg b))) (QRat.mul t t) := by
        have s := QRat.mul_lt_mul_of_pos_right (QRat.mul_pos hpb hpb) hhi2
        have eL := QRat.mul_congr (QRat.eq_refl D) (QRat.eq_symm (qrat_neg_mul_neg b b))
        have eR := QRat.eq_trans (QRat.mul_comm (QRat.mul hi hi) (QRat.mul b b))
          (QRat.eq_symm (qrat_mul_mul_mul_comm b hi b hi))
        exact QRat.lt_congr eL eR s
      exact Or.inr (Or.inl ⟨ht_pos, hnb_lt, hdom⟩)
    · -- Want Pos d ⟨eps - b*hi, b⟩. Since b*lo < b*sqrt(d), write ⟨eps - b*hi, b⟩ = ⟨eps - b*(hi - lo), 0⟩ + ⟨-b*lo, b⟩!
      have hbw : QRat.lt (QRat.mul b (QRat.sub hi lo)) eps := by
        have s := QRat.mul_lt_mul_of_pos_left hpb hn
        have eR : QRat.eq (QRat.mul b delta) eps :=
          QRat.eq_trans (qrat_mul_left_comm b eps (QRat.inv b))
            (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl eps) (QRat.mul_inv_cancel hbne)) (QRat.mul_one eps))
        exact QRat.lt_congr (QRat.eq_refl _) eR s
      have hm1 : Pos d ⟨QRat.sub eps (QRat.mul b (QRat.sub hi lo)), QRat.zero⟩ := by
        have hp : QRat.pos (QRat.sub eps (QRat.mul b (QRat.sub hi lo))) := (QRat.lt_iff_pos_sub _ _).mp hbw
        exact Or.inl ⟨natLe_of_lt hp, natLe_refl 0, Or.inl hp⟩
      have hm2 : Pos d ⟨QRat.neg (QRat.mul b lo), b⟩ := by
        have hlt : QRat.lt (QRat.neg (QRat.mul b lo)) QRat.zero :=
          (QRat.neg_lt_neg_iff QRat.zero (QRat.mul b lo)).mpr ((QRat.pos_iff_zero_lt _).mp (QRat.mul_pos hpb hlo_pos))
        have hdom : QRat.lt (QRat.mul (QRat.neg (QRat.mul b lo)) (QRat.neg (QRat.mul b lo)))
                            (QRat.mul D (QRat.mul b b)) := by
          have s := QRat.mul_lt_mul_of_pos_right (QRat.mul_pos hpb hpb) hlo2
          have eL := QRat.eq_trans (QRat.mul_comm (QRat.mul lo lo) (QRat.mul b b))
            (QRat.eq_trans (QRat.eq_symm (qrat_mul_mul_mul_comm b lo b lo))
              (QRat.eq_symm (qrat_neg_mul_neg (QRat.mul b lo) (QRat.mul b lo))))
          exact QRat.lt_congr eL (QRat.eq_refl _) s
        exact Or.inr (Or.inr ⟨hlt, hpb, hdom⟩)
      have hsum := pos_add hd hm1 hm2
      have heq : eq (add ⟨QRat.sub eps (QRat.mul b (QRat.sub hi lo)), QRat.zero⟩ ⟨QRat.neg (QRat.mul b lo), b⟩)
                    ⟨QRat.sub eps t, b⟩ := by
        constructor
        · have s1 := QRat.add_assoc eps (QRat.neg (QRat.mul b (QRat.sub hi lo))) (QRat.neg (QRat.mul b lo))
          have s2 : QRat.eq (QRat.add (QRat.neg (QRat.mul b (QRat.sub hi lo))) (QRat.neg (QRat.mul b lo)))
                            (QRat.neg t) :=
            QRat.eq_trans (QRat.eq_symm (QRat.neg_add _ _))
              (QRat.neg_congr (QRat.eq_trans (QRat.eq_symm (QRat.mul_add b (QRat.sub hi lo) lo))
                (QRat.mul_congr (QRat.eq_refl b) (QRat.sub_add_cancel hi lo))))
          exact QRat.eq_trans s1 (QRat.add_congr (QRat.eq_refl eps) s2)
        · exact QRat.zero_add b
      exact pos_congr d heq hsum
  | Or.inl hblt =>
    let nb := QRat.neg b
    have hpnb : QRat.pos nb := (QRat.neg_pos_iff b).mpr hblt
    have hnbne : ¬ QRat.eq nb QRat.zero :=
      fun h0 => QRat.lt_irrefl QRat.zero (QRat.lt_congr (QRat.eq_refl _) h0 ((QRat.pos_iff_zero_lt nb).mp hpnb))
    let delta := QRat.mul eps (QRat.inv nb)
    have hdelta : QRat.pos delta := QRat.mul_pos heps (QRat.inv_pos hpnb)
    let ⟨n, hn⟩ := bisect_width_lt hd delta hdelta
    let lo := (bisect d n).1
    let hi := (bisect d n).2
    have hinv := bisect_invariants hd n
    have hlo_pos : QRat.pos lo := hinv.1
    have hhi_pos : QRat.pos hi := hinv.2.1
    have hlo2 : QRat.lt (QRat.mul lo lo) D := hinv.2.2.1
    have hhi2 : QRat.lt D (QRat.mul hi hi) := hinv.2.2.2.1
    -- Take t = -(nb * lo) = b * lo: since lo < sqrt(d), t + nb*sqrt(d) = nb*(sqrt(d) - lo) > 0!
    -- And (eps - t) - nb*sqrt(d) = (eps - nb*(hi - lo)) + nb*(hi - sqrt(d)) > 0!
    let t := QRat.neg (QRat.mul nb lo)
    refine ⟨t, ?_, ?_⟩
    · have ht_lt : QRat.lt t QRat.zero :=
        (QRat.neg_lt_neg_iff QRat.zero (QRat.mul nb lo)).mpr ((QRat.pos_iff_zero_lt _).mp (QRat.mul_pos hpnb hlo_pos))
      have hdom : QRat.lt (QRat.mul t t) (QRat.mul D (QRat.mul nb nb)) := by
        have s := QRat.mul_lt_mul_of_pos_right (QRat.mul_pos hpnb hpnb) hlo2
        have eL := QRat.eq_trans (QRat.mul_comm (QRat.mul lo lo) (QRat.mul nb nb))
          (QRat.eq_trans (QRat.eq_symm (qrat_mul_mul_mul_comm nb lo nb lo))
            (QRat.eq_symm (qrat_neg_mul_neg (QRat.mul nb lo) (QRat.mul nb lo))))
        exact QRat.lt_congr eL (QRat.eq_refl _) s
      exact Or.inr (Or.inr ⟨ht_lt, hpnb, hdom⟩)
    · have hbw : QRat.lt (QRat.mul nb (QRat.sub hi lo)) eps := by
        have s := QRat.mul_lt_mul_of_pos_left hpnb hn
        have eR : QRat.eq (QRat.mul nb delta) eps :=
          QRat.eq_trans (qrat_mul_left_comm nb eps (QRat.inv nb))
            (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl eps) (QRat.mul_inv_cancel hnbne)) (QRat.mul_one eps))
        exact QRat.lt_congr (QRat.eq_refl _) eR s
      have hm1 : Pos d ⟨QRat.sub eps (QRat.mul nb (QRat.sub hi lo)), QRat.zero⟩ := by
        have hp : QRat.pos (QRat.sub eps (QRat.mul nb (QRat.sub hi lo))) := (QRat.lt_iff_pos_sub _ _).mp hbw
        exact Or.inl ⟨natLe_of_lt hp, natLe_refl 0, Or.inl hp⟩
      have hm2 : Pos d ⟨QRat.mul nb hi, b⟩ := by
        have hpos : QRat.pos (QRat.mul nb hi) := QRat.mul_pos hpnb hhi_pos
        have hdom : QRat.lt (QRat.mul D (QRat.mul b b)) (QRat.mul (QRat.mul nb hi) (QRat.mul nb hi)) := by
          have s := QRat.mul_lt_mul_of_pos_right (QRat.mul_pos hpnb hpnb) hhi2
          have eL := QRat.mul_congr (QRat.eq_refl D) (qrat_neg_mul_neg b b)
          have eR := QRat.eq_trans (QRat.mul_comm (QRat.mul hi hi) (QRat.mul nb nb))
            (QRat.eq_symm (qrat_mul_mul_mul_comm nb hi nb hi))
          exact QRat.lt_congr eL eR s
        exact Or.inr (Or.inl ⟨hpos, hblt, hdom⟩)
      have hsum := pos_add hd hm1 hm2
      have heq : eq (add ⟨QRat.sub eps (QRat.mul nb (QRat.sub hi lo)), QRat.zero⟩ ⟨QRat.mul nb hi, b⟩)
                    ⟨QRat.sub eps t, b⟩ := by
        constructor
        · have s1 := QRat.add_assoc eps (QRat.neg (QRat.mul nb (QRat.sub hi lo))) (QRat.mul nb hi)
          have s2 : QRat.eq (QRat.add (QRat.neg (QRat.mul nb (QRat.sub hi lo))) (QRat.mul nb hi))
                            (QRat.mul nb lo) := by
            have e1 : QRat.eq (QRat.mul nb hi) (QRat.add (QRat.mul nb (QRat.sub hi lo)) (QRat.mul nb lo)) :=
              QRat.eq_trans (QRat.mul_congr (QRat.eq_refl nb) (QRat.eq_symm (QRat.sub_add_cancel hi lo)))
                (QRat.mul_add nb (QRat.sub hi lo) lo)
            exact QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) e1)
              (QRat.eq_trans (QRat.eq_symm (QRat.add_assoc _ _ _))
                (QRat.eq_trans (QRat.add_congr (QRat.neg_add_self _) (QRat.eq_refl _))
                  (QRat.zero_add _)))
          exact QRat.eq_trans s1 (QRat.add_congr (QRat.eq_refl eps) s2)
        · exact QRat.zero_add b
      exact pos_congr d heq hsum

theorem pos_margin {d : Nat} (hd : NoRatSqrt d) (z : QPair) (hz : Pos d z) :
    ∃ eps : QRat, QRat.pos eps ∧ Pos d ⟨QRat.sub z.a eps, z.b⟩ := by
  let D := QRat.ofNat d
  have hD : QRat.pos D := (QRat.ofNat_pos_iff d).mpr (noRatSqrt_pos hd)
  match hz with
  | Or.inl ⟨ha, hb, Or.inl hpa⟩ =>
    refine ⟨QRat.half z.a, QRat.half_pos hpa, ?_⟩
    have hsub : QRat.eq (QRat.sub z.a (QRat.half z.a)) (QRat.half z.a) :=
      QRat.eq_trans (QRat.sub_congr (QRat.eq_symm (QRat.half_add_half z.a)) (QRat.eq_refl _))
        (QRat.add_sub_cancel (QRat.half z.a) (QRat.half z.a))
    have hp : QRat.pos (QRat.sub z.a (QRat.half z.a)) :=
      QRat.pos_congr (QRat.eq_symm hsub) (QRat.half_pos hpa)
    exact Or.inl ⟨natLe_of_lt hp, hb, Or.inl hp⟩
  | Or.inl ⟨ha, _, Or.inr hpb⟩ =>
    -- z.a >= 0, z.b > 0: take eps = z.b! Then (z.a - z.b, z.b) = (z.a, 0) + (-z.b, z.b), and (-z.b, z.b) > 0 since 1 < d!
    refine ⟨z.b, hpb, ?_⟩
    have h1 : Pos d ⟨QRat.neg z.b, z.b⟩ := by
      have hlt : QRat.lt (QRat.neg z.b) QRat.zero := (QRat.neg_lt_neg_iff QRat.zero z.b).mpr ((QRat.pos_iff_zero_lt z.b).mp hpb)
      have h1d : QRat.lt QRat.one D := (QRat.ofNat_lt_iff 1 d).mpr (noRatSqrt_gt_one hd)
      have hdom : QRat.lt (QRat.mul (QRat.neg z.b) (QRat.neg z.b)) (QRat.mul D (QRat.mul z.b z.b)) :=
        QRat.lt_congr (QRat.eq_trans (QRat.one_mul _) (QRat.eq_symm (qrat_neg_mul_neg z.b z.b)))
          (QRat.eq_refl _) (QRat.mul_lt_mul_of_pos_right (QRat.mul_pos hpb hpb) h1d)
      exact Or.inr (Or.inr ⟨hlt, hpb, hdom⟩)
    have h2 := pos_add_nonneg_left hd (x := ⟨z.a, QRat.zero⟩) ha (natLe_refl 0) h1
    have heq : eq (add ⟨z.a, QRat.zero⟩ ⟨QRat.neg z.b, z.b⟩) ⟨QRat.sub z.a z.b, z.b⟩ :=
      ⟨QRat.eq_refl _, QRat.zero_add z.b⟩
    exact pos_congr d heq h2
  | Or.inr (Or.inl ⟨hpa, hblt, hdom⟩) =>
    -- z.a > 0, z.b < 0, d*z.b^2 < z.a^2:
    -- Let M = z.a^2 - d*z.b^2 > 0, take eps = M * inv(2*z.a)!
    -- Then z.a - eps = (z.a^2 + d*z.b^2) / (2*z.a) > 0, and
    -- (z.a - eps)^2 - d*z.b^2 = (z.a^2 - d*z.b^2)^2 / (4*z.a^2) > 0!
    let M := QRat.sub (QRat.mul z.a z.a) (QRat.mul D (QRat.mul z.b z.b))
    have hM : QRat.pos M := (QRat.lt_iff_pos_sub _ _).mp hdom
    let twoA := QRat.mul (QRat.ofNat 2) z.a
    have h2a : QRat.pos twoA := QRat.mul_pos ((QRat.ofNat_pos_iff 2).mpr (nat_zero_lt_succ 1)) hpa
    have h2ane : ¬ QRat.eq twoA QRat.zero :=
      fun h0 => QRat.lt_irrefl QRat.zero (QRat.lt_congr (QRat.eq_refl _) h0 ((QRat.pos_iff_zero_lt _).mp h2a))
    let eps := QRat.mul M (QRat.inv twoA)
    have heps : QRat.pos eps := QRat.mul_pos hM (QRat.inv_pos h2a)
    refine ⟨eps, heps, ?_⟩
    have hsub_eq : QRat.eq (QRat.mul (QRat.sub z.a eps) twoA)
                           (QRat.add (QRat.mul z.a z.a) (QRat.mul D (QRat.mul z.b z.b))) := by
      have s1 := QRat.sub_mul z.a eps twoA
      have s2 := QRat.mul_congr (QRat.eq_refl z.a) (QRat.mul_comm (QRat.ofNat 2) z.a)
      have s3 := QRat.eq_trans (QRat.eq_symm (QRat.mul_assoc z.a z.a (QRat.ofNat 2)))
        (QRat.eq_trans (QRat.mul_comm _ (QRat.ofNat 2)) (qrat_two_mul (QRat.mul z.a z.a)))
      have s4 : QRat.eq (QRat.mul eps twoA) M :=
        QRat.eq_trans (QRat.mul_assoc M (QRat.inv twoA) twoA)
          (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl M)
            (QRat.eq_trans (QRat.mul_comm (QRat.inv twoA) twoA) (QRat.mul_inv_cancel h2ane)))
            (QRat.mul_one M))
      have s5 := QRat.eq_trans (QRat.add_congr (QRat.eq_trans s2 s3) (QRat.neg_congr s4))
        (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (qrat_neg_sub (QRat.mul z.a z.a) (QRat.mul D (QRat.mul z.b z.b))))
          (QRat.eq_trans (QRat.add_assoc (QRat.mul z.a z.a) (QRat.mul z.a z.a)
              (QRat.add (QRat.mul D (QRat.mul z.b z.b)) (QRat.neg (QRat.mul z.a z.a))))
            (QRat.add_congr (QRat.eq_refl _)
              (QRat.eq_trans (qrat_add_left_comm (QRat.mul z.a z.a) (QRat.mul D (QRat.mul z.b z.b)) (QRat.neg (QRat.mul z.a z.a)))
                (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (QRat.add_neg_self _))
                  (QRat.add_zero _))))))
      exact QRat.eq_trans s1 s5
    have hsub_pos : QRat.pos (QRat.sub z.a eps) := by
      have hp : QRat.pos (QRat.mul (QRat.sub z.a eps) twoA) :=
        QRat.pos_congr (QRat.eq_symm hsub_eq)
          (QRat.pos_add_nonneg (QRat.mul_pos hpa hpa) (QRat.mul_nonneg (natLe_of_lt hD) (QRat.sq_nonneg z.b)))
      have hlt : QRat.lt (QRat.mul QRat.zero twoA) (QRat.mul (QRat.sub z.a eps) twoA) :=
        QRat.lt_congr (QRat.eq_symm (QRat.zero_mul twoA)) (QRat.eq_refl _) ((QRat.pos_iff_zero_lt _).mp hp)
      exact (QRat.pos_iff_zero_lt _).mpr ((QRat.mul_lt_mul_of_pos_right_iff h2a).mp hlt)
    have hdom' : QRat.lt (QRat.mul D (QRat.mul z.b z.b))
                         (QRat.mul (QRat.sub z.a eps) (QRat.sub z.a eps)) := by
      -- Multiply both sides by twoA^2 = 4*z.a^2 > 0:
      -- RHS * twoA^2 = (z.a^2 + d*z.b^2)^2 = M^2 + 4*z.a^2*(d*z.b^2) = M^2 + (d*z.b^2)*twoA^2 > (d*z.b^2)*twoA^2!
      have htwoA2 : QRat.pos (QRat.mul twoA twoA) := QRat.mul_pos h2a h2a
      have hR : QRat.eq (QRat.mul (QRat.mul (QRat.sub z.a eps) (QRat.sub z.a eps)) (QRat.mul twoA twoA))
                        (QRat.mul (QRat.add (QRat.mul z.a z.a) (QRat.mul D (QRat.mul z.b z.b)))
                                  (QRat.add (QRat.mul z.a z.a) (QRat.mul D (QRat.mul z.b z.b)))) :=
        QRat.eq_trans (qrat_mul_mul_mul_comm (QRat.sub z.a eps) (QRat.sub z.a eps) twoA twoA)
          (QRat.mul_congr hsub_eq hsub_eq)
      let X := QRat.mul z.a z.a
      let Y := QRat.mul D (QRat.mul z.b z.b)
      have h4XY : QRat.eq (QRat.mul Y (QRat.mul twoA twoA))
                          (QRat.mul (QRat.ofNat 4) (QRat.mul X Y)) := by
        have s1 := qrat_mul_mul_mul_comm (QRat.ofNat 2) z.a (QRat.ofNat 2) z.a
        have s2 := QRat.mul_congr (QRat.eq_symm (QRat.ofNat_mul 2 2)) (QRat.eq_refl X)
        exact QRat.eq_trans (QRat.mul_congr (QRat.eq_refl Y) (QRat.eq_trans s1 s2))
          (QRat.eq_trans (qrat_mul_left_comm Y (QRat.ofNat 4) X)
            (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_comm Y X)))
      have hid : QRat.eq (QRat.add (QRat.mul M M) (QRat.mul (QRat.ofNat 4) (QRat.mul X Y)))
                         (QRat.mul (QRat.add X Y) (QRat.add X Y)) := by
        have hM2 : QRat.eq (QRat.mul M M)
            (QRat.add (QRat.add (QRat.mul X X) (QRat.neg (QRat.mul (QRat.ofNat 2) (QRat.mul X Y))))
                      (QRat.mul Y Y)) :=
          QRat.eq_trans (qrat_sq_add X (QRat.neg Y))
            (QRat.add_congr
              (QRat.add_congr (QRat.eq_refl _)
                (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl _) (QRat.mul_neg X Y)) (QRat.mul_neg _ _)))
              (qrat_neg_mul_neg Y Y))
        have h4eq : QRat.eq (QRat.mul (QRat.ofNat 4) (QRat.mul X Y))
                            (QRat.add (QRat.mul (QRat.ofNat 2) (QRat.mul X Y))
                                      (QRat.mul (QRat.ofNat 2) (QRat.mul X Y))) :=
          QRat.eq_trans (QRat.mul_congr (QRat.ofNat_add 2 2) (QRat.eq_refl _)) (QRat.add_mul _ _ _)
        have hsum1 : QRat.eq
            (QRat.add (QRat.add (QRat.add (QRat.mul X X) (QRat.neg (QRat.mul (QRat.ofNat 2) (QRat.mul X Y))))
                                (QRat.mul Y Y))
                      (QRat.add (QRat.mul (QRat.ofNat 2) (QRat.mul X Y))
                                (QRat.mul (QRat.ofNat 2) (QRat.mul X Y))))
            (QRat.add (QRat.add (QRat.mul X X) (QRat.mul (QRat.ofNat 2) (QRat.mul X Y)))
                      (QRat.mul Y Y)) := by
          have t1 := QRat.add_assoc (QRat.mul X X) (QRat.neg (QRat.mul (QRat.ofNat 2) (QRat.mul X Y))) (QRat.mul Y Y)
          have t2 := QRat.add_congr t1
            (QRat.eq_refl (QRat.add (QRat.mul (QRat.ofNat 2) (QRat.mul X Y)) (QRat.mul (QRat.ofNat 2) (QRat.mul X Y))))
          have t3 := QRat.add_assoc (QRat.mul X X)
            (QRat.add (QRat.neg (QRat.mul (QRat.ofNat 2) (QRat.mul X Y))) (QRat.mul Y Y))
            (QRat.add (QRat.mul (QRat.ofNat 2) (QRat.mul X Y)) (QRat.mul (QRat.ofNat 2) (QRat.mul X Y)))
          have t4 := qrat_add_add_add_comm (QRat.neg (QRat.mul (QRat.ofNat 2) (QRat.mul X Y))) (QRat.mul Y Y)
            (QRat.mul (QRat.ofNat 2) (QRat.mul X Y)) (QRat.mul (QRat.ofNat 2) (QRat.mul X Y))
          have t5 := QRat.eq_trans t4
            (QRat.eq_trans (QRat.add_congr (QRat.neg_add_self _) (QRat.add_comm _ _)) (QRat.zero_add _))
          exact QRat.eq_trans (QRat.eq_trans t2 t3)
            (QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) t5) (QRat.eq_symm (QRat.add_assoc _ _ _)))
        exact QRat.eq_trans (QRat.add_congr hM2 h4eq)
          (QRat.eq_trans hsum1 (QRat.eq_symm (qrat_sq_add X Y)))
      have hgt : QRat.lt (QRat.mul Y (QRat.mul twoA twoA))
                         (QRat.mul (QRat.mul (QRat.sub z.a eps) (QRat.sub z.a eps)) (QRat.mul twoA twoA)) := by
        have hposM2 : QRat.pos (QRat.mul M M) := QRat.mul_pos hM hM
        have hlt1 : QRat.lt (QRat.add QRat.zero (QRat.mul (QRat.ofNat 4) (QRat.mul X Y)))
                            (QRat.add (QRat.mul M M) (QRat.mul (QRat.ofNat 4) (QRat.mul X Y))) :=
          QRat.add_lt_add_right _ ((QRat.pos_iff_zero_lt _).mp hposM2)
        exact QRat.lt_congr (QRat.eq_trans (QRat.zero_add _) (QRat.eq_symm h4XY))
          (QRat.eq_trans hid (QRat.eq_symm hR)) hlt1
      exact (QRat.mul_lt_mul_of_pos_right_iff htwoA2).mp hgt
    exact Or.inr (Or.inl ⟨hsub_pos, hblt, hdom'⟩)
  | Or.inr (Or.inr ⟨halt, hpb, hdom⟩) =>
    -- z.a < 0, z.b > 0, z.a^2 < d*z.b^2:
    -- Let A = -z.a > 0, M = d*z.b^2 - A^2 > 0, Den = 2*A + M + 1 > 0, eps = M * inv(Den).
    -- Then eps < 1, so 2*A + eps < 2*A + 1 < Den, hence 2*A*eps + eps^2 = eps*(2*A + eps) < eps*Den = M,
    -- so (A + eps)^2 = A^2 + 2*A*eps + eps^2 < A^2 + M = d*z.b^2!
    let A := QRat.neg z.a
    have hA : QRat.pos A := (QRat.neg_pos_iff z.a).mpr halt
    have hA2 : QRat.lt (QRat.mul A A) (QRat.mul D (QRat.mul z.b z.b)) :=
      QRat.lt_congr (QRat.eq_symm (qrat_neg_mul_neg z.a z.a)) (QRat.eq_refl _) hdom
    let M := QRat.sub (QRat.mul D (QRat.mul z.b z.b)) (QRat.mul A A)
    have hM : QRat.pos M := (QRat.lt_iff_pos_sub _ _).mp hA2
    let twoA := QRat.mul (QRat.ofNat 2) A
    have h2A : QRat.pos twoA := QRat.mul_pos ((QRat.ofNat_pos_iff 2).mpr (nat_zero_lt_succ 1)) hA
    let Den := QRat.add (QRat.add twoA M) QRat.one
    have hDen : QRat.pos Den := QRat.pos_add (QRat.pos_add h2A hM) (nat_zero_lt_succ 0)
    have hDen_ne : ¬ QRat.eq Den QRat.zero :=
      fun h0 => QRat.lt_irrefl QRat.zero (QRat.lt_congr (QRat.eq_refl _) h0 ((QRat.pos_iff_zero_lt _).mp hDen))
    let eps := QRat.mul M (QRat.inv Den)
    have heps : QRat.pos eps := QRat.mul_pos hM (QRat.inv_pos hDen)
    refine ⟨eps, heps, ?_⟩
    have hsub_lt : QRat.lt (QRat.sub z.a eps) QRat.zero := by
      have hpos : QRat.pos (QRat.add A eps) := QRat.pos_add hA heps
      have heq : QRat.eq (QRat.neg (QRat.sub z.a eps)) (QRat.add A eps) :=
        QRat.eq_trans (qrat_neg_sub z.a eps) (QRat.add_comm eps A)
      exact (QRat.neg_pos_iff (QRat.sub z.a eps)).mp (QRat.pos_congr (QRat.eq_symm heq) hpos)
    have hM_lt_Den : QRat.lt M Den := by
      have h1 : QRat.lt M (QRat.add twoA M) :=
        QRat.lt_congr (QRat.zero_add M) (QRat.eq_refl _)
          (QRat.add_lt_add_right M ((QRat.pos_iff_zero_lt _).mp h2A))
      have h2 : QRat.lt (QRat.add twoA M) Den :=
        QRat.lt_congr (QRat.add_zero _) (QRat.eq_refl _)
          (QRat.add_lt_add_left (QRat.add twoA M) ((QRat.pos_iff_zero_lt _).mp (nat_zero_lt_succ 0)))
      exact QRat.lt_trans h1 h2
    have heps_lt_one : QRat.lt eps QRat.one := by
      have s := QRat.mul_lt_mul_of_pos_right (QRat.inv_pos hDen) hM_lt_Den
      exact QRat.lt_congr (QRat.eq_refl _) (QRat.mul_inv_cancel hDen_ne) s
    have h2A_eps_lt_Den : QRat.lt (QRat.add twoA eps) Den := by
      have s1 : QRat.lt (QRat.add twoA eps) (QRat.add twoA QRat.one) :=
        QRat.add_lt_add_left twoA heps_lt_one
      have s2 : QRat.lt (QRat.add twoA QRat.one) Den :=
        QRat.lt_congr (QRat.add_congr (QRat.add_zero twoA) (QRat.eq_refl _)) (QRat.eq_refl _)
          (QRat.add_lt_add_right QRat.one
            (QRat.add_lt_add_left twoA ((QRat.pos_iff_zero_lt _).mp hM)))
      exact QRat.lt_trans s1 s2
    have hinc_lt_M : QRat.lt (QRat.mul eps (QRat.add twoA eps)) M := by
      have s := QRat.mul_lt_mul_of_pos_left heps h2A_eps_lt_Den
      have eR : QRat.eq (QRat.mul eps Den) M :=
        QRat.eq_trans (QRat.mul_assoc M (QRat.inv Den) Den)
          (QRat.eq_trans (QRat.mul_congr (QRat.eq_refl M)
            (QRat.eq_trans (QRat.mul_comm (QRat.inv Den) Den) (QRat.mul_inv_cancel hDen_ne)))
            (QRat.mul_one M))
      exact QRat.lt_congr (QRat.eq_refl _) eR s
    have hAeps_sq : QRat.lt (QRat.mul (QRat.add A eps) (QRat.add A eps))
                            (QRat.mul D (QRat.mul z.b z.b)) := by
      have h1 : QRat.lt (QRat.add (QRat.mul A A) (QRat.mul eps (QRat.add twoA eps)))
                        (QRat.add (QRat.mul A A) M) :=
        QRat.add_lt_add_left (QRat.mul A A) hinc_lt_M
      have eL : QRat.eq (QRat.add (QRat.mul A A) (QRat.mul eps (QRat.add twoA eps)))
                        (QRat.mul (QRat.add A eps) (QRat.add A eps)) := by
        have s1 := QRat.mul_add eps twoA eps
        have s2 : QRat.eq (QRat.mul eps twoA) (QRat.mul (QRat.ofNat 2) (QRat.mul A eps)) :=
          QRat.eq_trans (QRat.mul_comm eps twoA) (QRat.mul_assoc (QRat.ofNat 2) A eps)
        exact QRat.eq_trans (QRat.add_congr (QRat.eq_refl _) (QRat.eq_trans s1 (QRat.add_congr s2 (QRat.eq_refl _))))
          (QRat.eq_trans (QRat.eq_symm (QRat.add_assoc _ _ _)) (QRat.eq_symm (qrat_sq_add A eps)))
      have eR : QRat.eq (QRat.add (QRat.mul A A) M) (QRat.mul D (QRat.mul z.b z.b)) :=
        QRat.eq_trans (QRat.add_comm _ _) (QRat.sub_add_cancel _ _)
      exact QRat.lt_congr eL eR h1
    have hdom' : QRat.lt (QRat.mul (QRat.sub z.a eps) (QRat.sub z.a eps))
                         (QRat.mul D (QRat.mul z.b z.b)) := by
      have heq : QRat.eq (QRat.neg (QRat.sub z.a eps)) (QRat.add A eps) :=
        QRat.eq_trans (qrat_neg_sub z.a eps) (QRat.add_comm eps A)
      exact QRat.lt_congr
        (QRat.eq_trans (QRat.mul_congr (QRat.eq_symm heq) (QRat.eq_symm heq))
          (qrat_neg_mul_neg (QRat.sub z.a eps) (QRat.sub z.a eps)))
        (QRat.eq_refl _) hAeps_sq
    exact Or.inr (Or.inr ⟨hsub_lt, hpb, hdom'⟩)

theorem qp_dense {d : Nat} (hd : NoRatSqrt d) (x y : QPair) (h : lt d x y) :
    ∃ q : QRat, lt d x (emb q) ∧ lt d (emb q) y := by
  let ⟨eps, heps, hmargin⟩ := pos_margin hd (sub y x) h
  let ⟨t, ht1, ht2⟩ := approx_sandwich hd x.b eps heps
  refine ⟨QRat.add x.a t, ?_, ?_⟩
  · have heq : eq ⟨t, QRat.neg x.b⟩ (sub (emb (QRat.add x.a t)) x) :=
      ⟨QRat.eq_symm (QRat.eq_trans (QRat.add_congr (QRat.add_comm x.a t) (QRat.eq_refl _))
          (QRat.add_sub_cancel t x.a)),
       QRat.eq_symm (QRat.zero_add (QRat.neg x.b))⟩
    exact pos_congr d heq ht1
  · have hsum := pos_add hd ht2 hmargin
    have heq : eq (add ⟨QRat.sub eps t, x.b⟩ ⟨QRat.sub (QRat.sub y.a x.a) eps, QRat.sub y.b x.b⟩)
                  (sub y (emb (QRat.add x.a t))) := by
      constructor
      · have s1 := QRat.add_comm (QRat.sub eps t) (QRat.sub (QRat.sub y.a x.a) eps)
        have s2 := qrat_sub_cancel_mid (QRat.sub y.a x.a) eps t
        have s3 := QRat.eq_trans (QRat.add_assoc y.a (QRat.neg x.a) (QRat.neg t))
          (QRat.add_congr (QRat.eq_refl y.a) (QRat.eq_symm (QRat.neg_add x.a t)))
        exact QRat.eq_trans s1 (QRat.eq_trans s2 s3)
      · exact QRat.eq_trans (QRat.add_comm x.b (QRat.sub y.b x.b))
          (QRat.eq_trans (QRat.sub_add_cancel y.b x.b) (QRat.eq_symm (QRat.add_zero y.b)))
    exact pos_congr d heq hsum

end QPair
end OrderedRationalPairs
