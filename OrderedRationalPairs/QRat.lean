import OrderedRationalPairs.Core

/-!
  OrderedRationalPairs.QRat — Exact unreduced rationals over DZ × (denPred + 1).
  Zero Quot, zero gcd, zero Nat sub/div/mod, zero axioms, zero Mathlib.
-/

namespace OrderedRationalPairs

def mulPred (a b : Nat) : Nat := a * b + a + b

theorem mulPred_succ (a b : Nat) : mulPred a b + 1 = (a + 1) * (b + 1) := by
  change (a * b + a + b) + 1 = (a + 1) * (b + 1)
  rw [nat_mul_succ (a + 1) b, nat_succ_mul a b]
  rw [nat_add_assoc (a * b) b (a + 1)]
  rw [nat_add_comm b (a + 1), ← nat_add_assoc (a * b) (a + 1) b]
  rw [← nat_add_assoc (a * b) a 1, nat_add_right_comm (a * b + a) b 1]

theorem dz_mul_left_comm (a b c : DZ) : DZ.eq (DZ.mul a (DZ.mul b c)) (DZ.mul b (DZ.mul a c)) :=
  DZ.eq_trans (DZ.eq_symm (DZ.mul_assoc a b c))
    (DZ.eq_trans (DZ.mul_congr_left c (DZ.mul_comm a b)) (DZ.mul_assoc b a c))

theorem dz_mul_right_comm (a b c : DZ) : DZ.eq (DZ.mul (DZ.mul a b) c) (DZ.mul (DZ.mul a c) b) :=
  DZ.eq_trans (DZ.mul_assoc a b c)
    (DZ.eq_trans (DZ.mul_congr_right a (DZ.mul_comm b c)) (DZ.eq_symm (DZ.mul_assoc a c b)))

theorem dz_mul_mul_mul_comm (a b c d : DZ) :
    DZ.eq (DZ.mul (DZ.mul a b) (DZ.mul c d)) (DZ.mul (DZ.mul a c) (DZ.mul b d)) :=
  DZ.eq_trans (DZ.mul_assoc a b (DZ.mul c d))
    (DZ.eq_trans (DZ.mul_congr_right a (dz_mul_left_comm b c d))
      (DZ.eq_symm (DZ.mul_assoc a c (DZ.mul b d))))

set_option genInjectivity false in
structure QRat where
  num : DZ
  denPred : Nat

namespace QRat

def den (q : QRat) : Nat := q.denPred + 1
def denZ (q : QRat) : DZ := DZ.ofNat q.den

theorem den_pos (q : QRat) : NatLt 0 q.den := nat_zero_lt_succ q.denPred

theorem denZ_pos (q : QRat) : DZ.pos q.denZ := (DZ.ofNat_pos_iff q.den).mpr (den_pos q)

theorem denZ_ne_zero (q : QRat) : ¬ DZ.eq q.denZ DZ.zero := by
  intro h
  have hp : DZ.pos DZ.zero := DZ.pos_congr h (denZ_pos q)
  exact natLt_irrefl 0 hp

def zero : QRat := ⟨DZ.zero, 0⟩
def one : QRat := ⟨DZ.one, 0⟩
def ofNat (n : Nat) : QRat := ⟨DZ.ofNat n, 0⟩
def ofDZ (z : DZ) : QRat := ⟨z, 0⟩

def add (x y : QRat) : QRat :=
  ⟨DZ.add (DZ.mul x.num y.denZ) (DZ.mul y.num x.denZ), mulPred x.denPred y.denPred⟩

def neg (x : QRat) : QRat := ⟨DZ.neg x.num, x.denPred⟩

def sub (x y : QRat) : QRat := add x (neg y)

def mul (x y : QRat) : QRat :=
  ⟨DZ.mul x.num y.num, mulPred x.denPred y.denPred⟩

def inv (x : QRat) : QRat :=
  match splitDiff x.num.p x.num.m with
  | (true, k) => ⟨DZ.ofNat x.den, k⟩
  | (false, k) => ⟨DZ.neg (DZ.ofNat x.den), k⟩

def half (x : QRat) : QRat := ⟨x.num, mulPred 1 x.denPred⟩

def mid (x y : QRat) : QRat := half (add x y)

def eq (x y : QRat) : Prop := DZ.eq (DZ.mul x.num y.denZ) (DZ.mul y.num x.denZ)
def lt (x y : QRat) : Prop := DZ.lt (DZ.mul x.num y.denZ) (DZ.mul y.num x.denZ)
def le (x y : QRat) : Prop := DZ.le (DZ.mul x.num y.denZ) (DZ.mul y.num x.denZ)
def pos (x : QRat) : Prop := DZ.pos x.num
def nonneg (x : QRat) : Prop := DZ.nonneg x.num
def ltBool (x y : QRat) : Bool := DZ.ltBool (DZ.mul x.num y.denZ) (DZ.mul y.num x.denZ)

theorem add_denZ (x y : QRat) : DZ.eq (add x y).denZ (DZ.mul x.denZ y.denZ) := by
  change DZ.eq (DZ.ofNat (mulPred x.denPred y.denPred + 1)) (DZ.mul (DZ.ofNat x.den) (DZ.ofNat y.den))
  rw [mulPred_succ]
  exact DZ.ofNat_mul x.den y.den

theorem mul_denZ (x y : QRat) : DZ.eq (mul x y).denZ (DZ.mul x.denZ y.denZ) :=
  add_denZ x y

theorem half_denZ (x : QRat) : DZ.eq (half x).denZ (DZ.mul (DZ.ofNat 2) x.denZ) := by
  change DZ.eq (DZ.ofNat (mulPred 1 x.denPred + 1)) (DZ.mul (DZ.ofNat 2) (DZ.ofNat x.den))
  rw [mulPred_succ]
  exact DZ.ofNat_mul 2 x.den

/-! ## Section 1: Equivalence relation and congruences -/

theorem eq_refl (x : QRat) : eq x x := DZ.eq_refl _

theorem eq_symm {x y : QRat} (h : eq x y) : eq y x := DZ.eq_symm h

theorem eq_trans {x y z : QRat} (h1 : eq x y) (h2 : eq y z) : eq x z := by
  have s1 : DZ.eq (DZ.mul (DZ.mul x.num z.denZ) y.denZ) (DZ.mul (DZ.mul y.num x.denZ) z.denZ) :=
    DZ.eq_trans (dz_mul_right_comm x.num z.denZ y.denZ) (DZ.mul_congr_left z.denZ h1)
  have s2 : DZ.eq (DZ.mul (DZ.mul y.num x.denZ) z.denZ) (DZ.mul (DZ.mul z.num x.denZ) y.denZ) :=
    DZ.eq_trans (dz_mul_right_comm y.num x.denZ z.denZ)
      (DZ.eq_trans (DZ.mul_congr_left x.denZ h2) (dz_mul_right_comm z.num y.denZ x.denZ))
  exact DZ.mul_right_cancel (denZ_ne_zero y) (DZ.eq_trans s1 s2)

theorem eq_zero_iff (x : QRat) : eq x zero ↔ DZ.eq x.num DZ.zero := by
  constructor
  · intro h
    have h1 : DZ.eq (DZ.mul x.num DZ.one) (DZ.mul DZ.zero x.denZ) := h
    exact DZ.eq_trans (DZ.eq_symm (DZ.mul_one x.num)) (DZ.eq_trans h1 (DZ.zero_mul x.denZ))
  · intro h
    show DZ.eq (DZ.mul x.num DZ.one) (DZ.mul DZ.zero x.denZ)
    exact DZ.eq_trans (DZ.mul_one x.num) (DZ.eq_trans h (DZ.eq_symm (DZ.zero_mul x.denZ)))

theorem add_congr {x1 x2 y1 y2 : QRat} (hx : eq x1 x2) (hy : eq y1 y2) :
    eq (add x1 y1) (add x2 y2) := by
  show DZ.eq (DZ.mul (add x1 y1).num (add x2 y2).denZ) (DZ.mul (add x2 y2).num (add x1 y1).denZ)
  have eL : DZ.eq (DZ.mul (add x1 y1).num (add x2 y2).denZ)
      (DZ.add (DZ.mul (DZ.mul x1.num x2.denZ) (DZ.mul y1.denZ y2.denZ))
              (DZ.mul (DZ.mul y1.num y2.denZ) (DZ.mul x1.denZ x2.denZ))) :=
    DZ.eq_trans (DZ.mul_congr_right _ (add_denZ x2 y2))
      (DZ.eq_trans (DZ.add_mul _ _ _)
        (DZ.add_congr (dz_mul_mul_mul_comm x1.num y1.denZ x2.denZ y2.denZ)
          (DZ.eq_trans (DZ.mul_congr_right _ (DZ.mul_comm x2.denZ y2.denZ))
            (dz_mul_mul_mul_comm y1.num x1.denZ y2.denZ x2.denZ))))
  have eR : DZ.eq (DZ.mul (add x2 y2).num (add x1 y1).denZ)
      (DZ.add (DZ.mul (DZ.mul x2.num x1.denZ) (DZ.mul y1.denZ y2.denZ))
              (DZ.mul (DZ.mul y2.num y1.denZ) (DZ.mul x1.denZ x2.denZ))) :=
    DZ.eq_trans (DZ.mul_congr_right _ (add_denZ x1 y1))
      (DZ.eq_trans (DZ.add_mul _ _ _)
        (DZ.add_congr
          (DZ.eq_trans (dz_mul_mul_mul_comm x2.num y2.denZ x1.denZ y1.denZ)
            (DZ.mul_congr_right _ (DZ.mul_comm y2.denZ y1.denZ)))
          (DZ.eq_trans (DZ.mul_congr_right _ (DZ.mul_comm x1.denZ y1.denZ))
            (DZ.eq_trans (dz_mul_mul_mul_comm y2.num x2.denZ y1.denZ x1.denZ)
              (DZ.mul_congr_right _ (DZ.mul_comm x2.denZ x1.denZ))))))
  exact DZ.eq_trans eL (DZ.eq_trans
    (DZ.add_congr (DZ.mul_congr_left _ hx) (DZ.mul_congr_left _ hy)) (DZ.eq_symm eR))

theorem neg_congr {x y : QRat} (h : eq x y) : eq (neg x) (neg y) := by
  show DZ.eq (DZ.mul (DZ.neg x.num) y.denZ) (DZ.mul (DZ.neg y.num) x.denZ)
  exact DZ.eq_trans (DZ.neg_mul x.num y.denZ)
    (DZ.eq_trans (DZ.neg_congr h) (DZ.eq_symm (DZ.neg_mul y.num x.denZ)))

theorem sub_congr {x1 x2 y1 y2 : QRat} (hx : eq x1 x2) (hy : eq y1 y2) :
    eq (sub x1 y1) (sub x2 y2) :=
  add_congr hx (neg_congr hy)

theorem mul_congr {x1 x2 y1 y2 : QRat} (hx : eq x1 x2) (hy : eq y1 y2) :
    eq (mul x1 y1) (mul x2 y2) := by
  show DZ.eq (DZ.mul (DZ.mul x1.num y1.num) (mul x2 y2).denZ)
             (DZ.mul (DZ.mul x2.num y2.num) (mul x1 y1).denZ)
  have eL := DZ.eq_trans (DZ.mul_congr_right _ (mul_denZ x2 y2))
    (dz_mul_mul_mul_comm x1.num y1.num x2.denZ y2.denZ)
  have eR := DZ.eq_trans (DZ.mul_congr_right _ (mul_denZ x1 y1))
    (dz_mul_mul_mul_comm x2.num y2.num x1.denZ y1.denZ)
  exact DZ.eq_trans eL (DZ.eq_trans (DZ.mul_congr hx hy) (DZ.eq_symm eR))

/-! ## Section 2: Field laws (up to QRat.eq) -/

theorem add_comm (x y : QRat) : eq (add x y) (add y x) := by
  show DZ.eq (DZ.mul (add x y).num (add y x).denZ) (DZ.mul (add y x).num (add x y).denZ)
  have hden : DZ.eq (add y x).denZ (add x y).denZ :=
    DZ.eq_trans (add_denZ y x) (DZ.eq_trans (DZ.mul_comm y.denZ x.denZ) (DZ.eq_symm (add_denZ x y)))
  exact DZ.mul_congr (DZ.add_comm _ _) hden

theorem add_assoc (x y z : QRat) : eq (add (add x y) z) (add x (add y z)) := by
  show DZ.eq (DZ.mul (add (add x y) z).num (add x (add y z)).denZ)
             (DZ.mul (add x (add y z)).num (add (add x y) z).denZ)
  have dL : DZ.eq (add (add x y) z).denZ (DZ.mul (DZ.mul x.denZ y.denZ) z.denZ) :=
    DZ.eq_trans (add_denZ (add x y) z) (DZ.mul_congr_left z.denZ (add_denZ x y))
  have dR : DZ.eq (add x (add y z)).denZ (DZ.mul (DZ.mul x.denZ y.denZ) z.denZ) :=
    DZ.eq_trans (add_denZ x (add y z))
      (DZ.eq_trans (DZ.mul_congr_right x.denZ (add_denZ y z)) (DZ.eq_symm (DZ.mul_assoc _ _ _)))
  have nL : DZ.eq (add (add x y) z).num
      (DZ.add (DZ.add (DZ.mul (DZ.mul x.num y.denZ) z.denZ) (DZ.mul (DZ.mul y.num x.denZ) z.denZ))
              (DZ.mul z.num (DZ.mul x.denZ y.denZ))) :=
    DZ.add_congr (DZ.add_mul _ _ _) (DZ.mul_congr_right z.num (add_denZ x y))
  have nR : DZ.eq (add x (add y z)).num
      (DZ.add (DZ.add (DZ.mul (DZ.mul x.num y.denZ) z.denZ) (DZ.mul (DZ.mul y.num x.denZ) z.denZ))
              (DZ.mul z.num (DZ.mul x.denZ y.denZ))) := by
    have t1 : DZ.eq (DZ.mul x.num (add y z).denZ) (DZ.mul (DZ.mul x.num y.denZ) z.denZ) :=
      DZ.eq_trans (DZ.mul_congr_right x.num (add_denZ y z)) (DZ.eq_symm (DZ.mul_assoc _ _ _))
    have t2 : DZ.eq (DZ.mul (add y z).num x.denZ)
        (DZ.add (DZ.mul (DZ.mul y.num x.denZ) z.denZ) (DZ.mul z.num (DZ.mul x.denZ y.denZ))) :=
      DZ.eq_trans (DZ.add_mul _ _ _)
        (DZ.add_congr (dz_mul_right_comm y.num z.denZ x.denZ)
          (DZ.eq_trans (DZ.mul_assoc z.num y.denZ x.denZ)
            (DZ.mul_congr_right z.num (DZ.mul_comm y.denZ x.denZ))))
    exact DZ.eq_trans (DZ.add_congr t1 t2) (DZ.eq_symm (DZ.add_assoc _ _ _))
  exact DZ.mul_congr (DZ.eq_trans nL (DZ.eq_symm nR)) (DZ.eq_trans dR (DZ.eq_symm dL))

theorem add_zero (x : QRat) : eq (add x zero) x := by
  show DZ.eq (DZ.mul (DZ.add (DZ.mul x.num DZ.one) (DZ.mul DZ.zero x.denZ)) x.denZ)
             (DZ.mul x.num (add x zero).denZ)
  have hn : DZ.eq (DZ.add (DZ.mul x.num DZ.one) (DZ.mul DZ.zero x.denZ)) x.num :=
    DZ.eq_trans (DZ.add_congr (DZ.mul_one x.num) (DZ.zero_mul x.denZ)) (DZ.add_zero x.num)
  have hd : DZ.eq (add x zero).denZ x.denZ :=
    DZ.eq_trans (add_denZ x zero) (DZ.mul_one x.denZ)
  exact DZ.eq_trans (DZ.mul_congr_left x.denZ hn)
    (DZ.mul_congr_right x.num (DZ.eq_symm hd))

theorem zero_add (x : QRat) : eq (add zero x) x :=
  eq_trans (add_comm zero x) (add_zero x)

theorem add_neg_self (x : QRat) : eq (add x (neg x)) zero := by
  apply (eq_zero_iff (add x (neg x))).mpr
  show DZ.eq (DZ.add (DZ.mul x.num x.denZ) (DZ.mul (DZ.neg x.num) x.denZ)) DZ.zero
  exact DZ.eq_trans (DZ.add_congr (DZ.eq_refl _) (DZ.neg_mul x.num x.denZ)) (DZ.add_neg_self _)

theorem neg_add_self (x : QRat) : eq (add (neg x) x) zero :=
  eq_trans (add_comm (neg x) x) (add_neg_self x)

theorem sub_self (x : QRat) : eq (sub x x) zero := add_neg_self x

theorem neg_neg (x : QRat) : neg (neg x) = x := rfl

theorem neg_add (x y : QRat) : eq (neg (add x y)) (add (neg x) (neg y)) := by
  show DZ.eq (DZ.mul (DZ.neg (add x y).num) (add (neg x) (neg y)).denZ)
             (DZ.mul (add (neg x) (neg y)).num (add x y).denZ)
  have hn : DZ.eq (DZ.neg (add x y).num) (add (neg x) (neg y)).num := by
    show DZ.eq (DZ.add (DZ.neg (DZ.mul x.num y.denZ)) (DZ.neg (DZ.mul y.num x.denZ)))
               (DZ.add (DZ.mul (DZ.neg x.num) y.denZ) (DZ.mul (DZ.neg y.num) x.denZ))
    exact DZ.add_congr (DZ.eq_symm (DZ.neg_mul x.num y.denZ)) (DZ.eq_symm (DZ.neg_mul y.num x.denZ))
  exact DZ.mul_congr_left _ hn

theorem sub_add_cancel (x y : QRat) : eq (add (sub x y) y) x :=
  eq_trans (add_assoc x (neg y) y) (eq_trans (add_congr (eq_refl x) (neg_add_self y)) (add_zero x))

theorem add_sub_cancel (x y : QRat) : eq (sub (add x y) y) x :=
  eq_trans (add_assoc x y (neg y)) (eq_trans (add_congr (eq_refl x) (add_neg_self y)) (add_zero x))

theorem mul_comm (x y : QRat) : eq (mul x y) (mul y x) := by
  show DZ.eq (DZ.mul (DZ.mul x.num y.num) (mul y x).denZ) (DZ.mul (DZ.mul y.num x.num) (mul x y).denZ)
  have hden : DZ.eq (mul y x).denZ (mul x y).denZ :=
    DZ.eq_trans (mul_denZ y x) (DZ.eq_trans (DZ.mul_comm y.denZ x.denZ) (DZ.eq_symm (mul_denZ x y)))
  exact DZ.mul_congr (DZ.mul_comm x.num y.num) hden

theorem mul_assoc (x y z : QRat) : eq (mul (mul x y) z) (mul x (mul y z)) := by
  show DZ.eq (DZ.mul (DZ.mul (DZ.mul x.num y.num) z.num) (mul x (mul y z)).denZ)
             (DZ.mul (DZ.mul x.num (DZ.mul y.num z.num)) (mul (mul x y) z).denZ)
  have hd : DZ.eq (mul x (mul y z)).denZ (mul (mul x y) z).denZ :=
    DZ.eq_trans (mul_denZ x (mul y z))
      (DZ.eq_trans (DZ.mul_congr_right x.denZ (mul_denZ y z))
        (DZ.eq_trans (DZ.eq_symm (DZ.mul_assoc _ _ _))
          (DZ.eq_trans (DZ.mul_congr_left z.denZ (DZ.eq_symm (mul_denZ x y)))
            (DZ.eq_symm (mul_denZ (mul x y) z)))))
  exact DZ.mul_congr (DZ.mul_assoc x.num y.num z.num) hd

theorem mul_one (x : QRat) : eq (mul x one) x := by
  show DZ.eq (DZ.mul (DZ.mul x.num DZ.one) x.denZ) (DZ.mul x.num (mul x one).denZ)
  have hd : DZ.eq (mul x one).denZ x.denZ :=
    DZ.eq_trans (mul_denZ x one) (DZ.mul_one x.denZ)
  exact DZ.eq_trans (DZ.mul_congr_left x.denZ (DZ.mul_one x.num))
    (DZ.mul_congr_right x.num (DZ.eq_symm hd))

theorem one_mul (x : QRat) : eq (mul one x) x :=
  eq_trans (mul_comm one x) (mul_one x)

theorem mul_zero (x : QRat) : eq (mul x zero) zero :=
  (eq_zero_iff (mul x zero)).mpr (DZ.mul_zero x.num)

theorem zero_mul (x : QRat) : eq (mul zero x) zero :=
  eq_trans (mul_comm zero x) (mul_zero x)

theorem mul_neg (x y : QRat) : eq (mul x (neg y)) (neg (mul x y)) := by
  show DZ.eq (DZ.mul (DZ.mul x.num (DZ.neg y.num)) (mul x y).denZ)
             (DZ.mul (DZ.neg (DZ.mul x.num y.num)) (mul x (neg y)).denZ)
  exact DZ.mul_congr_left _ (DZ.mul_neg x.num y.num)

theorem neg_mul (x y : QRat) : eq (mul (neg x) y) (neg (mul x y)) :=
  eq_trans (mul_comm (neg x) y) (eq_trans (mul_neg y x) (neg_congr (mul_comm y x)))

theorem mul_add (x y z : QRat) : eq (mul x (add y z)) (add (mul x y) (mul x z)) := by
  show DZ.eq (DZ.mul (mul x (add y z)).num (add (mul x y) (mul x z)).denZ)
             (DZ.mul (add (mul x y) (mul x z)).num (mul x (add y z)).denZ)
  have dL : DZ.eq (mul x (add y z)).denZ (DZ.mul x.denZ (DZ.mul y.denZ z.denZ)) :=
    DZ.eq_trans (mul_denZ x (add y z)) (DZ.mul_congr_right x.denZ (add_denZ y z))
  have dR : DZ.eq (add (mul x y) (mul x z)).denZ
      (DZ.mul x.denZ (DZ.mul x.denZ (DZ.mul y.denZ z.denZ))) :=
    DZ.eq_trans (add_denZ (mul x y) (mul x z))
      (DZ.eq_trans (DZ.mul_congr (mul_denZ x y) (mul_denZ x z))
        (DZ.eq_trans (dz_mul_mul_mul_comm x.denZ y.denZ x.denZ z.denZ)
          (DZ.mul_assoc x.denZ x.denZ (DZ.mul y.denZ z.denZ))))
  have nR : DZ.eq (add (mul x y) (mul x z)).num (DZ.mul (mul x (add y z)).num x.denZ) := by
    have t1 : DZ.eq (DZ.mul (DZ.mul x.num y.num) (mul x z).denZ)
        (DZ.mul (DZ.mul x.num (DZ.mul y.num z.denZ)) x.denZ) :=
      DZ.eq_trans (DZ.mul_congr_right _ (mul_denZ x z))
        (DZ.eq_trans (dz_mul_mul_mul_comm x.num y.num x.denZ z.denZ)
          (DZ.eq_trans (DZ.mul_congr_left _ (DZ.mul_comm x.num x.denZ))
            (DZ.eq_trans (DZ.mul_assoc x.denZ x.num (DZ.mul y.num z.denZ))
              (DZ.mul_comm x.denZ _))))
    have t2 : DZ.eq (DZ.mul (DZ.mul x.num z.num) (mul x y).denZ)
        (DZ.mul (DZ.mul x.num (DZ.mul z.num y.denZ)) x.denZ) :=
      DZ.eq_trans (DZ.mul_congr_right _ (mul_denZ x y))
        (DZ.eq_trans (dz_mul_mul_mul_comm x.num z.num x.denZ y.denZ)
          (DZ.eq_trans (DZ.mul_congr_left _ (DZ.mul_comm x.num x.denZ))
            (DZ.eq_trans (DZ.mul_assoc x.denZ x.num (DZ.mul z.num y.denZ))
              (DZ.mul_comm x.denZ _))))
    exact DZ.eq_trans (DZ.add_congr t1 t2)
      (DZ.eq_trans (DZ.eq_symm (DZ.add_mul _ _ x.denZ))
        (DZ.mul_congr_left x.denZ (DZ.eq_symm (DZ.mul_add x.num _ _))))
  have eL : DZ.eq (DZ.mul (mul x (add y z)).num (add (mul x y) (mul x z)).denZ)
      (DZ.mul (DZ.mul (mul x (add y z)).num x.denZ) (DZ.mul x.denZ (DZ.mul y.denZ z.denZ))) :=
    DZ.eq_trans (DZ.mul_congr_right _ dR) (DZ.eq_symm (DZ.mul_assoc _ _ _))
  have eR : DZ.eq (DZ.mul (add (mul x y) (mul x z)).num (mul x (add y z)).denZ)
      (DZ.mul (DZ.mul (mul x (add y z)).num x.denZ) (DZ.mul x.denZ (DZ.mul y.denZ z.denZ))) :=
    DZ.mul_congr nR dL
  exact DZ.eq_trans eL (DZ.eq_symm eR)

theorem add_mul (x y z : QRat) : eq (mul (add x y) z) (add (mul x z) (mul y z)) :=
  eq_trans (mul_comm (add x y) z)
    (eq_trans (mul_add z x y) (add_congr (mul_comm z x) (mul_comm z y)))

theorem mul_sub (x y z : QRat) : eq (mul x (sub y z)) (sub (mul x y) (mul x z)) :=
  eq_trans (mul_add x y (neg z)) (add_congr (eq_refl _) (mul_neg x z))

theorem sub_mul (x y z : QRat) : eq (mul (sub x y) z) (sub (mul x z) (mul y z)) :=
  eq_trans (add_mul x (neg y) z) (add_congr (eq_refl _) (neg_mul y z))

theorem mul_inv_cancel {x : QRat} (hx : ¬ eq x zero) : eq (mul x (inv x)) one := by
  have hne : x.num.p ≠ x.num.m := fun he => hx ((eq_zero_iff x).mpr ((DZ.eq_zero_iff x.num).mpr he))
  unfold inv
  match hs : splitDiff x.num.p x.num.m with
  | (true, k) =>
    have hspec : x.num.m + (k + 1) = x.num.p := splitDiff_pos_spec x.num.p x.num.m k hne hs
    have hnum : DZ.eq x.num (DZ.ofNat (k + 1)) := by
      show x.num.p + 0 = (k + 1) + x.num.m
      rw [nat_add_comm (k + 1) x.num.m]
      exact hspec.symm
    show DZ.eq (DZ.mul (DZ.mul x.num (DZ.ofNat x.den)) DZ.one)
               (DZ.mul DZ.one (mul x ⟨DZ.ofNat x.den, k⟩).denZ)
    have hL : DZ.eq (DZ.mul (DZ.mul x.num (DZ.ofNat x.den)) DZ.one)
                    (DZ.mul (DZ.ofNat x.den) (DZ.ofNat (k + 1))) :=
      DZ.eq_trans (DZ.mul_one _)
        (DZ.eq_trans (DZ.mul_congr_left _ hnum) (DZ.mul_comm _ _))
    have hR : DZ.eq (DZ.mul DZ.one (mul x ⟨DZ.ofNat x.den, k⟩).denZ)
                    (DZ.mul (DZ.ofNat x.den) (DZ.ofNat (k + 1))) :=
      DZ.eq_trans (DZ.one_mul _) (mul_denZ x ⟨DZ.ofNat x.den, k⟩)
    exact DZ.eq_trans hL (DZ.eq_symm hR)
  | (false, k) =>
    have hspec : x.num.p + (k + 1) = x.num.m := splitDiff_neg_spec x.num.p x.num.m k hs
    have hnum : DZ.eq x.num (DZ.neg (DZ.ofNat (k + 1))) := by
      show x.num.p + (k + 1) = 0 + x.num.m
      rw [nat_zero_add]
      exact hspec
    show DZ.eq (DZ.mul (DZ.mul x.num (DZ.neg (DZ.ofNat x.den))) DZ.one)
               (DZ.mul DZ.one (mul x ⟨DZ.neg (DZ.ofNat x.den), k⟩).denZ)
    have hL : DZ.eq (DZ.mul (DZ.mul x.num (DZ.neg (DZ.ofNat x.den))) DZ.one)
                    (DZ.mul (DZ.ofNat x.den) (DZ.ofNat (k + 1))) := by
      have s1 := DZ.eq_trans (DZ.mul_one (DZ.mul x.num (DZ.neg (DZ.ofNat x.den))))
        (DZ.mul_congr_left (DZ.neg (DZ.ofNat x.den)) hnum)
      have s2 := DZ.eq_trans s1 (DZ.neg_mul (DZ.ofNat (k + 1)) (DZ.neg (DZ.ofNat x.den)))
      have s3 := DZ.eq_trans s2 (DZ.neg_congr (DZ.mul_neg (DZ.ofNat (k + 1)) (DZ.ofNat x.den)))
      exact DZ.eq_trans s3 (DZ.mul_comm _ _)
    have hR : DZ.eq (DZ.mul DZ.one (mul x ⟨DZ.neg (DZ.ofNat x.den), k⟩).denZ)
                    (DZ.mul (DZ.ofNat x.den) (DZ.ofNat (k + 1))) :=
      DZ.eq_trans (DZ.one_mul _) (mul_denZ x ⟨DZ.neg (DZ.ofNat x.den), k⟩)
    exact DZ.eq_trans hL (DZ.eq_symm hR)

theorem inv_congr {x y : QRat} (hx : ¬ eq x zero) (h : eq x y) : eq (inv x) (inv y) := by
  have hy : ¬ eq y zero := fun hy0 => hx (eq_trans h hy0)
  have h1 : eq (inv x) (mul (inv x) (mul y (inv y))) :=
    eq_symm (eq_trans (mul_congr (eq_refl (inv x)) (mul_inv_cancel hy)) (mul_one (inv x)))
  have h2 : eq (mul (inv x) (mul y (inv y))) (mul (mul x (inv x)) (inv y)) :=
    eq_trans (eq_symm (mul_assoc (inv x) y (inv y)))
      (mul_congr (eq_trans (mul_comm (inv x) y) (mul_congr (eq_symm h) (eq_refl (inv x)))) (eq_refl (inv y)))
  have h3 : eq (mul (mul x (inv x)) (inv y)) (inv y) :=
    eq_trans (mul_congr (mul_inv_cancel hx) (eq_refl (inv y))) (one_mul (inv y))
  exact eq_trans h1 (eq_trans h2 h3)

theorem mul_eq_zero_iff {x y : QRat} : eq (mul x y) zero ↔ eq x zero ∨ eq y zero := by
  constructor
  · intro h
    have h' : DZ.eq (DZ.mul x.num y.num) DZ.zero := (eq_zero_iff (mul x y)).mp h
    match DZ.mul_eq_zero_iff.mp h' with
    | Or.inl hx => exact Or.inl ((eq_zero_iff x).mpr hx)
    | Or.inr hy => exact Or.inr ((eq_zero_iff y).mpr hy)
  · intro h
    match h with
    | Or.inl hx => exact eq_trans (mul_congr hx (eq_refl y)) (zero_mul y)
    | Or.inr hy => exact eq_trans (mul_congr (eq_refl x) hy) (mul_zero x)

theorem ofNat_add (a b : Nat) : eq (ofNat (a + b)) (add (ofNat a) (ofNat b)) := by
  show DZ.eq (DZ.mul (DZ.ofNat (a + b)) (add (ofNat a) (ofNat b)).denZ)
             (DZ.mul (DZ.add (DZ.mul (DZ.ofNat a) DZ.one) (DZ.mul (DZ.ofNat b) DZ.one)) DZ.one)
  have h1 := DZ.mul_one (DZ.ofNat (a + b))
  have h2 := DZ.eq_trans (DZ.mul_one _) (DZ.add_congr (DZ.mul_one (DZ.ofNat a)) (DZ.mul_one (DZ.ofNat b)))
  exact DZ.eq_trans h1 (DZ.eq_symm h2)

theorem ofNat_mul (a b : Nat) : eq (ofNat (a * b)) (mul (ofNat a) (ofNat b)) := by
  show DZ.eq (DZ.mul (DZ.ofNat (a * b)) DZ.one) (DZ.mul (DZ.mul (DZ.ofNat a) (DZ.ofNat b)) DZ.one)
  exact DZ.mul_congr_left DZ.one (DZ.ofNat_mul a b)

theorem ofNat_eq_iff (a b : Nat) : eq (ofNat a) (ofNat b) ↔ a = b := by
  constructor
  · intro h
    have h1 : DZ.eq (DZ.mul (DZ.ofNat a) DZ.one) (DZ.mul (DZ.ofNat b) DZ.one) := h
    have h2 : DZ.eq (DZ.ofNat a) (DZ.ofNat b) :=
      DZ.eq_trans (DZ.eq_symm (DZ.mul_one _)) (DZ.eq_trans h1 (DZ.mul_one _))
    exact (DZ.ofNat_eq_iff a b).mp h2
  · intro h
    rw [h]
    exact eq_refl _

theorem ofNat_lt_iff (a b : Nat) : lt (ofNat a) (ofNat b) ↔ NatLt a b := by
  constructor
  · intro h
    have h1 : DZ.lt (DZ.ofNat a) (DZ.ofNat b) :=
      DZ.lt_congr (DZ.mul_one _) (DZ.mul_one _) h
    exact (DZ.ofNat_lt_iff a b).mp h1
  · intro h
    exact DZ.lt_congr (DZ.eq_symm (DZ.mul_one _)) (DZ.eq_symm (DZ.mul_one _))
      ((DZ.ofNat_lt_iff a b).mpr h)

theorem ofNat_pos_iff (a : Nat) : pos (ofNat a) ↔ NatLt 0 a := DZ.ofNat_pos_iff a

theorem ofNat_nonneg (a : Nat) : nonneg (ofNat a) := DZ.ofNat_nonneg a

/-! ## Section 3: Total order on QRat -/

theorem lt_congr {x1 x2 y1 y2 : QRat} (hx : eq x1 x2) (hy : eq y1 y2) (h : lt x1 y1) :
    lt x2 y2 := by
  have hd : DZ.pos (DZ.mul x2.denZ y2.denZ) := DZ.mul_pos (denZ_pos x2) (denZ_pos y2)
  have h1 : DZ.lt (DZ.mul (DZ.mul x1.num y1.denZ) (DZ.mul x2.denZ y2.denZ))
                  (DZ.mul (DZ.mul y1.num x1.denZ) (DZ.mul x2.denZ y2.denZ)) :=
    DZ.mul_lt_mul_of_pos_right hd h
  have eL : DZ.eq (DZ.mul (DZ.mul x1.num y1.denZ) (DZ.mul x2.denZ y2.denZ))
                  (DZ.mul (DZ.mul x2.num y2.denZ) (DZ.mul x1.denZ y1.denZ)) :=
    DZ.eq_trans (dz_mul_mul_mul_comm x1.num y1.denZ x2.denZ y2.denZ)
      (DZ.eq_trans (DZ.mul_congr_left _ hx)
        (DZ.eq_trans (DZ.mul_congr_right _ (DZ.mul_comm y1.denZ y2.denZ))
          (dz_mul_mul_mul_comm x2.num x1.denZ y2.denZ y1.denZ)))
  have eR : DZ.eq (DZ.mul (DZ.mul y1.num x1.denZ) (DZ.mul x2.denZ y2.denZ))
                  (DZ.mul (DZ.mul y2.num x2.denZ) (DZ.mul x1.denZ y1.denZ)) :=
    DZ.eq_trans (DZ.mul_congr_right _ (DZ.mul_comm x2.denZ y2.denZ))
      (DZ.eq_trans (dz_mul_mul_mul_comm y1.num x1.denZ y2.denZ x2.denZ)
        (DZ.eq_trans (DZ.mul_congr_left _ hy)
          (DZ.eq_trans (DZ.mul_congr_right _ (DZ.mul_comm x1.denZ x2.denZ))
            (DZ.eq_trans (dz_mul_mul_mul_comm y2.num y1.denZ x2.denZ x1.denZ)
              (DZ.mul_congr_right _ (DZ.mul_comm y1.denZ x1.denZ))))))
  have h2 := DZ.lt_congr eL eR h1
  exact (DZ.mul_lt_mul_of_pos_right_iff (DZ.mul_pos (denZ_pos x1) (denZ_pos y1))).mp h2

theorem le_congr {x1 x2 y1 y2 : QRat} (hx : eq x1 x2) (hy : eq y1 y2) (h : le x1 y1) :
    le x2 y2 := by
  have hd : DZ.pos (DZ.mul x2.denZ y2.denZ) := DZ.mul_pos (denZ_pos x2) (denZ_pos y2)
  have h1 := DZ.mul_le_mul_of_pos_right hd h
  have eL : DZ.eq (DZ.mul (DZ.mul x1.num y1.denZ) (DZ.mul x2.denZ y2.denZ))
                  (DZ.mul (DZ.mul x2.num y2.denZ) (DZ.mul x1.denZ y1.denZ)) :=
    DZ.eq_trans (dz_mul_mul_mul_comm x1.num y1.denZ x2.denZ y2.denZ)
      (DZ.eq_trans (DZ.mul_congr_left _ hx)
        (DZ.eq_trans (DZ.mul_congr_right _ (DZ.mul_comm y1.denZ y2.denZ))
          (dz_mul_mul_mul_comm x2.num x1.denZ y2.denZ y1.denZ)))
  have eR : DZ.eq (DZ.mul (DZ.mul y1.num x1.denZ) (DZ.mul x2.denZ y2.denZ))
                  (DZ.mul (DZ.mul y2.num x2.denZ) (DZ.mul x1.denZ y1.denZ)) :=
    DZ.eq_trans (DZ.mul_congr_right _ (DZ.mul_comm x2.denZ y2.denZ))
      (DZ.eq_trans (dz_mul_mul_mul_comm y1.num x1.denZ y2.denZ x2.denZ)
        (DZ.eq_trans (DZ.mul_congr_left _ hy)
          (DZ.eq_trans (DZ.mul_congr_right _ (DZ.mul_comm x1.denZ x2.denZ))
            (DZ.eq_trans (dz_mul_mul_mul_comm y2.num y1.denZ x2.denZ x1.denZ)
              (DZ.mul_congr_right _ (DZ.mul_comm y1.denZ x1.denZ))))))
  have h2 := DZ.le_congr eL eR h1
  exact (DZ.mul_le_mul_of_pos_right_iff (DZ.mul_pos (denZ_pos x1) (denZ_pos y1))).mp h2

theorem pos_iff_zero_lt (x : QRat) : pos x ↔ lt zero x := by
  constructor
  · intro h
    show DZ.lt (DZ.mul DZ.zero x.denZ) (DZ.mul x.num DZ.one)
    exact DZ.lt_congr (DZ.eq_symm (DZ.zero_mul x.denZ)) (DZ.eq_symm (DZ.mul_one x.num))
      ((DZ.pos_iff_zero_lt x.num).mp h)
  · intro h
    have h1 : DZ.lt DZ.zero x.num :=
      DZ.lt_congr (DZ.zero_mul x.denZ) (DZ.mul_one x.num) h
    exact (DZ.pos_iff_zero_lt x.num).mpr h1

theorem nonneg_iff_zero_le (x : QRat) : nonneg x ↔ le zero x := by
  constructor
  · intro h
    show DZ.le (DZ.mul DZ.zero x.denZ) (DZ.mul x.num DZ.one)
    exact DZ.le_congr (DZ.eq_symm (DZ.zero_mul x.denZ)) (DZ.eq_symm (DZ.mul_one x.num))
      ((DZ.nonneg_iff_zero_le x.num).mp h)
  · intro h
    have h1 : DZ.le DZ.zero x.num :=
      DZ.le_congr (DZ.zero_mul x.denZ) (DZ.mul_one x.num) h
    exact (DZ.nonneg_iff_zero_le x.num).mpr h1

theorem pos_congr {x y : QRat} (h : eq x y) (hx : pos x) : pos y :=
  (pos_iff_zero_lt y).mpr (lt_congr (eq_refl zero) h ((pos_iff_zero_lt x).mp hx))

theorem nonneg_congr {x y : QRat} (h : eq x y) (hx : nonneg x) : nonneg y :=
  (nonneg_iff_zero_le y).mpr (le_congr (eq_refl zero) h ((nonneg_iff_zero_le x).mp hx))

theorem lt_irrefl (x : QRat) : ¬ lt x x := DZ.lt_irrefl _

theorem le_refl (x : QRat) : le x x := DZ.le_refl _

theorem le_of_lt {x y : QRat} (h : lt x y) : le x y := DZ.le_of_lt h

theorem le_of_eq {x y : QRat} (h : eq x y) : le x y := DZ.le_of_eq h

theorem not_le_of_lt {x y : QRat} (h : lt x y) : ¬ le y x := DZ.not_le_of_lt h

theorem trichotomy (x y : QRat) : lt x y ∨ eq x y ∨ lt y x :=
  DZ.trichotomy (DZ.mul x.num y.denZ) (DZ.mul y.num x.denZ)

theorem lt_trans {x y z : QRat} (h1 : lt x y) (h2 : lt y z) : lt x z := by
  have a1 : DZ.lt (DZ.mul (DZ.mul x.num y.denZ) z.denZ) (DZ.mul (DZ.mul y.num x.denZ) z.denZ) :=
    DZ.mul_lt_mul_of_pos_right (denZ_pos z) h1
  have a2 : DZ.lt (DZ.mul (DZ.mul y.num z.denZ) x.denZ) (DZ.mul (DZ.mul z.num y.denZ) x.denZ) :=
    DZ.mul_lt_mul_of_pos_right (denZ_pos x) h2
  have a2' : DZ.lt (DZ.mul (DZ.mul y.num x.denZ) z.denZ) (DZ.mul (DZ.mul z.num x.denZ) y.denZ) :=
    DZ.lt_congr (dz_mul_right_comm y.num z.denZ x.denZ) (dz_mul_right_comm z.num y.denZ x.denZ) a2
  have a3 := DZ.lt_trans a1 a2'
  have a3' := DZ.lt_congr (dz_mul_right_comm x.num y.denZ z.denZ) (DZ.eq_refl _) a3
  exact (DZ.mul_lt_mul_of_pos_right_iff (denZ_pos y)).mp a3'

theorem le_trans {x y z : QRat} (h1 : le x y) (h2 : le y z) : le x z :=
  match trichotomy x y with
  | Or.inl hxy =>
    match trichotomy y z with
    | Or.inl hyz => le_of_lt (lt_trans hxy hyz)
    | Or.inr (Or.inl hyz) => le_of_lt (lt_congr (eq_refl x) hyz hxy)
    | Or.inr (Or.inr hzy) => False.elim (not_le_of_lt hzy h2)
  | Or.inr (Or.inl hxy) => le_congr (eq_symm hxy) (eq_refl z) h2
  | Or.inr (Or.inr hyx) => False.elim (not_le_of_lt hyx h1)

theorem lt_of_lt_of_le {x y z : QRat} (h1 : lt x y) (h2 : le y z) : lt x z :=
  match trichotomy y z with
  | Or.inl hlt => lt_trans h1 hlt
  | Or.inr (Or.inl heq) => lt_congr (eq_refl x) heq h1
  | Or.inr (Or.inr hgt) => False.elim (not_le_of_lt hgt h2)

theorem lt_of_le_of_lt {x y z : QRat} (h1 : le x y) (h2 : lt y z) : lt x z :=
  match trichotomy x y with
  | Or.inl hlt => lt_trans hlt h2
  | Or.inr (Or.inl heq) => lt_congr (eq_symm heq) (eq_refl z) h2
  | Or.inr (Or.inr hgt) => False.elim (not_le_of_lt hgt h1)

theorem lt_iff_pos_sub (x y : QRat) : lt x y ↔ pos (sub y x) := by
  have he : DZ.eq (sub y x).num (DZ.sub (DZ.mul y.num x.denZ) (DZ.mul x.num y.denZ)) :=
    DZ.add_congr (DZ.eq_refl _) (DZ.neg_mul x.num y.denZ)
  constructor
  · intro h
    exact DZ.pos_congr (DZ.eq_symm he) ((DZ.lt_iff_pos_sub _ _).mp h)
  · intro h
    exact (DZ.lt_iff_pos_sub _ _).mpr (DZ.pos_congr he h)

theorem neg_lt_neg_iff (x y : QRat) : lt (neg y) (neg x) ↔ lt x y := by
  constructor
  · intro h
    have h1 : DZ.lt (DZ.neg (DZ.mul y.num x.denZ)) (DZ.neg (DZ.mul x.num y.denZ)) :=
      DZ.lt_congr (DZ.neg_mul y.num x.denZ) (DZ.neg_mul x.num y.denZ) h
    exact (DZ.neg_lt_neg_iff _ _).mp h1
  · intro h
    exact DZ.lt_congr (DZ.eq_symm (DZ.neg_mul y.num x.denZ)) (DZ.eq_symm (DZ.neg_mul x.num y.denZ))
      ((DZ.neg_lt_neg_iff _ _).mpr h)

theorem neg_pos_iff (x : QRat) : pos (neg x) ↔ lt x zero := by
  constructor
  · intro h
    have h1 : lt zero (neg x) := (pos_iff_zero_lt (neg x)).mp h
    have h2 : lt (neg zero) (neg x) := lt_congr (eq_refl zero) (eq_refl (neg x)) h1
    exact (neg_lt_neg_iff x zero).mp h2
  · intro h
    have h1 : lt (neg zero) (neg x) := (neg_lt_neg_iff x zero).mpr h
    exact (pos_iff_zero_lt (neg x)).mpr (lt_congr (eq_refl zero) (eq_refl (neg x)) h1)

theorem add_lt_add_right {x y : QRat} (z : QRat) (h : lt x y) : lt (add x z) (add y z) := by
  have hsub : pos (sub y x) := (lt_iff_pos_sub x y).mp h
  have heq : eq (sub (add y z) (add x z)) (sub y x) := by
    have s1 := eq_trans (add_congr (eq_refl (add y z)) (neg_add x z)) (add_assoc y z (add (neg x) (neg z)))
    have s2 := eq_trans s1 (add_congr (eq_refl y)
      (eq_trans (add_comm z (add (neg x) (neg z)))
        (eq_trans (add_assoc (neg x) (neg z) z)
          (eq_trans (add_congr (eq_refl (neg x)) (neg_add_self z)) (add_zero (neg x))))))
    exact s2
  exact (lt_iff_pos_sub _ _).mpr (pos_congr (eq_symm heq) hsub)

theorem add_lt_add_left {x y : QRat} (z : QRat) (h : lt x y) : lt (add z x) (add z y) :=
  lt_congr (add_comm x z) (add_comm y z) (add_lt_add_right z h)

theorem add_le_add_right {x y : QRat} (z : QRat) (h : le x y) : le (add x z) (add y z) :=
  match trichotomy x y with
  | Or.inl hlt => le_of_lt (add_lt_add_right z hlt)
  | Or.inr (Or.inl heq) => le_of_eq (add_congr heq (eq_refl z))
  | Or.inr (Or.inr hgt) => False.elim (not_le_of_lt hgt h)

theorem add_le_add_left {x y : QRat} (z : QRat) (h : le x y) : le (add z x) (add z y) :=
  le_congr (add_comm x z) (add_comm y z) (add_le_add_right z h)

theorem add_lt_add {x1 y1 x2 y2 : QRat} (h1 : lt x1 y1) (h2 : lt x2 y2) :
    lt (add x1 x2) (add y1 y2) :=
  lt_trans (add_lt_add_right x2 h1) (add_lt_add_left y1 h2)

theorem pos_add {x y : QRat} (hx : pos x) (hy : pos y) : pos (add x y) := by
  show DZ.pos (DZ.add (DZ.mul x.num y.denZ) (DZ.mul y.num x.denZ))
  exact DZ.pos_add (DZ.mul_pos hx (denZ_pos y)) (DZ.mul_pos hy (denZ_pos x))

theorem pos_add_nonneg {x y : QRat} (hx : pos x) (hy : nonneg y) : pos (add x y) := by
  have hx' : lt zero x := (pos_iff_zero_lt x).mp hx
  have hy' : le zero y := (nonneg_iff_zero_le y).mp hy
  have h1 : lt (add zero zero) (add x y) :=
    lt_of_lt_of_le (add_lt_add_right zero hx') (add_le_add_left x hy')
  exact (pos_iff_zero_lt (add x y)).mpr (lt_congr (add_zero zero) (eq_refl _) h1)

theorem mul_pos {x y : QRat} (hx : pos x) (hy : pos y) : pos (mul x y) :=
  DZ.mul_pos hx hy

theorem mul_nonneg {x y : QRat} (hx : nonneg x) (hy : nonneg y) : nonneg (mul x y) := by
  match trichotomy zero x with
  | Or.inl hxp =>
    match trichotomy zero y with
    | Or.inl hyp => exact natLe_of_lt (mul_pos ((pos_iff_zero_lt x).mpr hxp) ((pos_iff_zero_lt y).mpr hyp))
    | Or.inr (Or.inl hy0) =>
      exact nonneg_congr (eq_symm (eq_trans (mul_congr (eq_refl x) (eq_symm hy0)) (mul_zero x))) (natLe_refl 0)
    | Or.inr (Or.inr hyn) => exact False.elim (not_le_of_lt hyn ((nonneg_iff_zero_le y).mp hy))
  | Or.inr (Or.inl hx0) =>
    exact nonneg_congr (eq_symm (eq_trans (mul_congr (eq_symm hx0) (eq_refl y)) (zero_mul y))) (natLe_refl 0)
  | Or.inr (Or.inr hxn) => exact False.elim (not_le_of_lt hxn ((nonneg_iff_zero_le x).mp hx))

theorem inv_pos {x : QRat} (hx : pos x) : pos (inv x) := by
  have hne : ¬ eq x zero := fun h0 => lt_irrefl zero (lt_congr (eq_refl zero) h0 ((pos_iff_zero_lt x).mp hx))
  have hmul : eq (mul x (inv x)) one := mul_inv_cancel hne
  match trichotomy zero (inv x) with
  | Or.inl hp => exact (pos_iff_zero_lt (inv x)).mpr hp
  | Or.inr (Or.inl h0) =>
    have h1 : eq one zero := eq_trans (eq_symm hmul) (eq_trans (mul_congr (eq_refl x) (eq_symm h0)) (mul_zero x))
    exact False.elim (lt_irrefl zero (lt_congr (eq_refl zero) h1 ((pos_iff_zero_lt one).mp (nat_zero_lt_succ 0))))
  | Or.inr (Or.inr hn) =>
    have hneg : pos (neg (inv x)) := (neg_pos_iff (inv x)).mpr hn
    have hp : pos (mul x (neg (inv x))) := mul_pos hx hneg
    have hneg1 : pos (neg one) := pos_congr (eq_trans (mul_neg x (inv x)) (neg_congr hmul)) hp
    have h1lt0 : lt one zero := (neg_pos_iff one).mp hneg1
    exact False.elim (lt_irrefl zero (lt_trans ((pos_iff_zero_lt one).mp (nat_zero_lt_succ 0)) h1lt0))

theorem mul_lt_mul_of_pos_right {x y z : QRat} (hz : pos z) (h : lt x y) :
    lt (mul x z) (mul y z) := by
  have hsub : pos (sub y x) := (lt_iff_pos_sub x y).mp h
  have hp : pos (mul (sub y x) z) := mul_pos hsub hz
  exact (lt_iff_pos_sub _ _).mpr (pos_congr (sub_mul y x z) hp)

theorem mul_lt_mul_of_pos_left {x y z : QRat} (hz : pos z) (h : lt x y) :
    lt (mul z x) (mul z y) :=
  lt_congr (mul_comm x z) (mul_comm y z) (mul_lt_mul_of_pos_right hz h)

theorem mul_lt_mul_of_pos_right_iff {x y z : QRat} (hz : pos z) :
    lt (mul x z) (mul y z) ↔ lt x y := by
  constructor
  · intro h
    match trichotomy x y with
    | Or.inl hlt => exact hlt
    | Or.inr (Or.inl heq) =>
      exact False.elim (lt_irrefl (mul y z) (lt_congr (mul_congr heq (eq_refl z)) (eq_refl _) h))
    | Or.inr (Or.inr hgt) =>
      exact False.elim (lt_irrefl (mul x z) (lt_trans h (mul_lt_mul_of_pos_right hz hgt)))
  · exact mul_lt_mul_of_pos_right hz

theorem mul_le_mul_of_nonneg_right {x y z : QRat} (hz : nonneg z) (h : le x y) :
    le (mul x z) (mul y z) := by
  match trichotomy zero z with
  | Or.inl hzp =>
    match trichotomy x y with
    | Or.inl hlt => exact le_of_lt (mul_lt_mul_of_pos_right ((pos_iff_zero_lt z).mpr hzp) hlt)
    | Or.inr (Or.inl heq) => exact le_of_eq (mul_congr heq (eq_refl z))
    | Or.inr (Or.inr hgt) => exact False.elim (not_le_of_lt hgt h)
  | Or.inr (Or.inl hz0) =>
    exact le_of_eq (eq_trans (mul_congr (eq_refl x) (eq_symm hz0))
      (eq_trans (mul_zero x) (eq_symm (eq_trans (mul_congr (eq_refl y) (eq_symm hz0)) (mul_zero y)))))
  | Or.inr (Or.inr hzn) => exact False.elim (not_le_of_lt hzn ((nonneg_iff_zero_le z).mp hz))

theorem sq_pos_of_ne_zero {x : QRat} (hx : ¬ eq x zero) : pos (mul x x) :=
  DZ.sq_pos_of_ne_zero (fun h0 => hx ((eq_zero_iff x).mpr h0))

theorem sq_nonneg (x : QRat) : nonneg (mul x x) := DZ.sq_nonneg x.num

theorem sq_lt_sq_of_nonneg {x y : QRat} (hx : nonneg x) (h : lt x y) :
    lt (mul x x) (mul y y) := by
  have hy : pos y := (pos_iff_zero_lt y).mpr (lt_of_le_of_lt ((nonneg_iff_zero_le x).mp hx) h)
  have h1 : le (mul x x) (mul x y) :=
    le_congr (mul_comm x x) (mul_comm y x) (mul_le_mul_of_nonneg_right hx (le_of_lt h))
  have h2 : lt (mul x y) (mul y y) := mul_lt_mul_of_pos_right hy h
  exact lt_of_le_of_lt h1 h2

theorem sq_le_sq_of_nonneg {x y : QRat} (hx : nonneg x) (h : le x y) :
    le (mul x x) (mul y y) :=
  match trichotomy x y with
  | Or.inl hlt => le_of_lt (sq_lt_sq_of_nonneg hx hlt)
  | Or.inr (Or.inl heq) => le_of_eq (mul_congr heq heq)
  | Or.inr (Or.inr hgt) => False.elim (not_le_of_lt hgt h)

theorem lt_of_sq_lt_sq {x y : QRat} (hy : nonneg y) (h : lt (mul x x) (mul y y)) : lt x y := by
  match trichotomy x y with
  | Or.inl hlt => exact hlt
  | Or.inr (Or.inl heq) =>
    exact False.elim (lt_irrefl (mul x x) (lt_congr (eq_refl _) (mul_congr (eq_symm heq) (eq_symm heq)) h))
  | Or.inr (Or.inr hgt) =>
    exact False.elim (not_le_of_lt h (le_of_lt (sq_lt_sq_of_nonneg hy hgt)))

theorem le_of_sq_le {x y : QRat} (hy : nonneg y) (h : le (mul x x) (mul y y)) : le x y := by
  match trichotomy x y with
  | Or.inl hlt => exact le_of_lt hlt
  | Or.inr (Or.inl heq) => exact le_of_eq heq
  | Or.inr (Or.inr hgt) =>
    exact False.elim (not_le_of_lt (sq_lt_sq_of_nonneg hy hgt) h)

/-! ## Section 4: Exact halving, midpoint density, Bool comparator, and Archimedean bound -/

theorem two_mul_half (x : QRat) : eq (mul (ofNat 2) (half x)) x := by
  show DZ.eq (DZ.mul (DZ.mul (DZ.ofNat 2) x.num) x.denZ) (DZ.mul x.num (mul (ofNat 2) (half x)).denZ)
  have hd : DZ.eq (mul (ofNat 2) (half x)).denZ (DZ.mul (DZ.ofNat 2) x.denZ) :=
    DZ.eq_trans (mul_denZ (ofNat 2) (half x))
      (DZ.eq_trans (DZ.one_mul (half x).denZ) (half_denZ x))
  exact DZ.eq_trans (DZ.mul_assoc (DZ.ofNat 2) x.num x.denZ)
    (DZ.eq_trans (dz_mul_left_comm (DZ.ofNat 2) x.num x.denZ)
      (DZ.mul_congr_right x.num (DZ.eq_symm hd)))

theorem half_add_half (x : QRat) : eq (add (half x) (half x)) x := by
  have h1 : eq (add (half x) (half x)) (mul (ofNat 2) (half x)) := by
    have t := add_mul one one (half x)
    have h2 : eq (add one one) (ofNat 2) := eq_symm (ofNat_add 1 1)
    exact eq_symm (eq_trans (mul_congr (eq_symm h2) (eq_refl _))
      (eq_trans t (add_congr (one_mul _) (one_mul _))))
  exact eq_trans h1 (two_mul_half x)

theorem half_pos {x : QRat} (hx : pos x) : pos (half x) := hx

theorem lt_mid {x y : QRat} (h : lt x y) : lt x (mid x y) := by
  have h1 : lt (add x x) (add x y) := add_lt_add_left x h
  have h2 : lt (mul (ofNat 2) x) (mul (ofNat 2) (mid x y)) := by
    have eL : eq (add x x) (mul (ofNat 2) x) :=
      eq_symm (eq_trans (mul_congr (ofNat_add 1 1) (eq_refl x))
        (eq_trans (add_mul one one x) (add_congr (one_mul x) (one_mul x))))
    have eR : eq (add x y) (mul (ofNat 2) (mid x y)) := eq_symm (two_mul_half (add x y))
    exact lt_congr eL eR h1
  have h2' : lt (mul x (ofNat 2)) (mul (mid x y) (ofNat 2)) :=
    lt_congr (mul_comm _ _) (mul_comm _ _) h2
  exact (mul_lt_mul_of_pos_right_iff ((ofNat_pos_iff 2).mpr (nat_zero_lt_succ 1))).mp h2'

theorem mid_lt {x y : QRat} (h : lt x y) : lt (mid x y) y := by
  have h1 : lt (add x y) (add y y) := add_lt_add_right y h
  have h2 : lt (mul (ofNat 2) (mid x y)) (mul (ofNat 2) y) := by
    have eL : eq (add x y) (mul (ofNat 2) (mid x y)) := eq_symm (two_mul_half (add x y))
    have eR : eq (add y y) (mul (ofNat 2) y) :=
      eq_symm (eq_trans (mul_congr (ofNat_add 1 1) (eq_refl y))
        (eq_trans (add_mul one one y) (add_congr (one_mul y) (one_mul y))))
    exact lt_congr eL eR h1
  have h2' : lt (mul (mid x y) (ofNat 2)) (mul y (ofNat 2)) :=
    lt_congr (mul_comm _ _) (mul_comm _ _) h2
  exact (mul_lt_mul_of_pos_right_iff ((ofNat_pos_iff 2).mpr (nat_zero_lt_succ 1))).mp h2'

theorem qrat_dense {x y : QRat} (h : lt x y) : ∃ q : QRat, lt x q ∧ lt q y :=
  ⟨mid x y, lt_mid h, mid_lt h⟩

theorem ltBool_true_iff (x y : QRat) : ltBool x y = true ↔ lt x y :=
  DZ.ltBool_true_iff _ _

theorem ltBool_false_iff (x y : QRat) : ltBool x y = false ↔ le y x :=
  DZ.ltBool_false_iff _ _

theorem archimedean (target delta : QRat) (hd : pos delta) :
    ∃ n : Nat, lt target (mul delta (ofNat (pow2 n))) := by
  let ⟨k, hk⟩ := hd
  have hnum_ge_one : DZ.le DZ.one delta.num := by
    show NatLe (1 + delta.num.m) (delta.num.p + 0)
    rw [nat_add_comm 1 delta.num.m, ← hk]
    exact ⟨k, by rw [nat_add_assoc, nat_add_comm 1 k, nat_add_zero]; rfl⟩
  have hbound : NatLt target.num.p (pow2 (target.num.p * delta.den + target.num.p + delta.den)) :=
    natLt_of_le_of_lt
      (natLe_trans ⟨target.num.p * delta.den, nat_add_comm _ _⟩ ⟨delta.den, rfl⟩)
      (nat_lt_pow2 _)
  let N : Nat := target.num.p * delta.den + target.num.p + delta.den
  refine ⟨N, ?_⟩
  have hlt1 : NatLt (target.num.p * delta.den) (pow2 N) := by
    have hle : NatLe (target.num.p * delta.den) N :=
      natLe_trans ⟨target.num.p, rfl⟩ ⟨delta.den, rfl⟩
    exact natLt_of_le_of_lt hle (nat_lt_pow2 N)
  have hle_t : le target (ofNat target.num.p) := by
    show DZ.le (DZ.mul target.num DZ.one) (DZ.mul (DZ.ofNat target.num.p) target.denZ)
    have eL := DZ.mul_one target.num
    have eR := DZ.ofNat_mul target.num.p target.den
    refine DZ.le_congr (DZ.eq_symm eL) eR ?_
    show NatLe (target.num.p + 0) (target.num.p * (target.denPred + 1) + target.num.m)
    rw [nat_mul_succ]
    exact natLe_trans ⟨target.num.p * target.denPred, nat_add_comm _ _⟩ ⟨target.num.m, rfl⟩
  have hlt2 : lt (ofNat target.num.p) (mul delta (ofNat (pow2 N))) := by
    have hden_ge : le (⟨DZ.one, delta.denPred⟩ : QRat) delta := by
      show DZ.le (DZ.mul DZ.one delta.denZ) (DZ.mul delta.num delta.denZ)
      exact DZ.mul_le_mul_of_pos_right (denZ_pos delta) hnum_ge_one
    have hmul_le : le (mul ⟨DZ.one, delta.denPred⟩ (ofNat (pow2 N))) (mul delta (ofNat (pow2 N))) :=
      mul_le_mul_of_nonneg_right (ofNat_nonneg (pow2 N)) hden_ge
    have hlt_small : lt (ofNat target.num.p) (mul ⟨DZ.one, delta.denPred⟩ (ofNat (pow2 N))) := by
      show DZ.lt (DZ.mul (DZ.ofNat target.num.p) (mul ⟨DZ.one, delta.denPred⟩ (ofNat (pow2 N))).denZ)
                 (DZ.mul (DZ.mul DZ.one (DZ.ofNat (pow2 N))) DZ.one)
      have eL : DZ.eq (DZ.mul (DZ.ofNat target.num.p) (mul ⟨DZ.one, delta.denPred⟩ (ofNat (pow2 N))).denZ)
                      (DZ.ofNat (target.num.p * delta.den)) :=
        DZ.eq_trans (DZ.mul_congr_right _
          (DZ.eq_trans (mul_denZ ⟨DZ.one, delta.denPred⟩ (ofNat (pow2 N))) (DZ.mul_one delta.denZ)))
          (DZ.eq_symm (DZ.ofNat_mul target.num.p delta.den))
      have eR : DZ.eq (DZ.mul (DZ.mul DZ.one (DZ.ofNat (pow2 N))) DZ.one) (DZ.ofNat (pow2 N)) :=
        DZ.eq_trans (DZ.mul_one _) (DZ.one_mul _)
      exact DZ.lt_congr (DZ.eq_symm eL) (DZ.eq_symm eR) ((DZ.ofNat_lt_iff _ _).mpr hlt1)
    exact lt_of_lt_of_le hlt_small hmul_le
  exact lt_of_le_of_lt hle_t hlt2

end QRat
end OrderedRationalPairs
