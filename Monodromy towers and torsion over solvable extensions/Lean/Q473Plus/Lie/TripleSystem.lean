import Mathlib
namespace Q473Plus.Lie.Triple

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (b : V →ₗ[K] V →ₗ[K] V)

abbrev Coords (V : Type*) := V × V × V

def quad (x : Coords V) : Coords V :=
  (b x.2.1 x.2.2, b x.2.2 x.1, b x.1 x.2.1)

def residual (x : Coords V) : Coords V :=
  quad b x - ((2 : K) • x.2.1, (2 : K) • x.1, x.2.2)

def differential (x : Coords V) : Coords V →+ Coords V where
  toFun y := (b x.2.1 y.2.2 + b y.2.1 x.2.2 - (2 : K) • y.2.1,
    b x.2.2 y.1 + b y.2.2 x.1 - (2 : K) • y.1,
    b x.1 y.2.1 + b y.1 x.2.1 - y.2.2)
  map_zero' := by simp
  map_add' := by
    intro y z
    ext <;> simp only [Prod.fst_add, Prod.snd_add, map_add, LinearMap.add_apply, smul_add] <;> abel

def boundary (x : Coords V) : Coords V →+ V where
  toFun y := b x.1 y.1 + b x.2.1 y.2.1 + b x.2.2 y.2.2
  map_zero' := by simp
  map_add' := by
    intro y z
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    abel

theorem expansion (x y : Coords V) :
    residual b (x-y) = residual b x - differential b x y + quad b y := by
  ext <;> simp only [residual, quad, differential, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, map_sub, LinearMap.sub_apply, smul_sub] <;> abel

theorem bianchi (jac : ∀ x y z, b x (b y z) + b y (b z x) + b z (b x y) = 0)
    (skew : ∀ x y, b x y = - b y x) (alt : ∀ x, b x x = 0) (x : Coords V) :
    boundary b x (residual b x) = 0 := by
  change b x.1 (b x.2.1 x.2.2 - (2 : K) • x.2.1) +
    b x.2.1 (b x.2.2 x.1 - (2 : K) • x.1) + b x.2.2 (b x.1 x.2.1 - x.2.2) = 0
  rw [map_sub, map_sub, map_sub, map_smul, map_smul, alt, skew x.2.1 x.1, smul_neg]
  exact Eq.trans (by abel) (jac x.1 x.2.1 x.2.2)

theorem exact_triple (x : Coords V) (h : residual b x = 0) :
    b x.1 x.2.1 = x.2.2 ∧ b x.2.2 x.1 = (2 : K) • x.1 ∧ b x.2.1 x.2.2 = (2 : K) • x.2.1 := by
  have eq := sub_eq_zero.mp h
  exact ⟨congrArg (fun z : Coords V => z.2.2) eq, congrArg (fun z : Coords V => z.2.1) eq,
    congrArg Prod.fst eq⟩

end Q473Plus.Lie.Triple
