import Q484.Crystal.KahlerPrimitivePD
import Q484.Crystal.KahlerSmooth

namespace Q484.Crystal
open KaehlerDifferential
universe u
variable {R B A : Type u} [CommRing R] [CommRing B] [CommRing A]
  [Algebra R B] [Algebra R A]

theorem smallPull (f : B →ₐ[R] A) :
    ∃ F : Ω[B⁄R] →ₗ[R] Ω[A⁄R], (∀ x, F (D R B x) = D R A (f x)) ∧
      ∀ (x : B) w, F (x • w) = f x • F w := by
  letI : Algebra B A := f.toRingHom.toAlgebra
  letI : IsScalarTower R B A := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  refine ⟨(KaehlerDifferential.map R R B A).restrictScalars R,
    fun x => KaehlerDifferential.map_D R R B A x, ?_⟩
  intro x w
  exact (map_smul (KaehlerDifferential.map R R B A) x w).trans
    (algebraMap_smul A x _).symm

theorem smallIntegral (f g : B →ₐ[R] A) (h : ∀ x y, (g x - f x) * (g y - f y) = 0) :
    ∃ F : Ω[B⁄R] →ₗ[R] A, (∀ x, F (D R B x) = g x - f x) ∧
      ∀ (x : B) w, F (x • w) = f x * F w := by
  letI : Algebra B A := f.toRingHom.toAlgebra
  letI : IsScalarTower R B A := IsScalarTower.of_algebraMap_eq fun r => (f.commutes r).symm
  let d : Derivation R B A := Derivation.mk' (g.toLinearMap - f.toLinearMap) (by
    intro x y
    rw [Algebra.smul_def,Algebra.smul_def]
    change g (x*y) - f (x*y) = f x * (g y - f y) + f y * (g x - f x)
    rw [map_mul,map_mul]
    linear_combination h x y)
  refine ⟨d.liftKaehlerDifferential.restrictScalars R,
    fun x => d.liftKaehlerDifferential_comp_D x, ?_⟩
  intro x w
  exact (map_smul d.liftKaehlerDifferential x w).trans (Algebra.smul_def x _)

structure SmallSystem {J : Type*} (φ : J → B →ₐ[R] A) extends PrimitiveSystem R B A J where
  agrees : toPrimitiveSystem.f = φ
  pull_pair : ∀ i (x y : B), pull i (x • D R B y) = φ i x • D R A (φ i y)
  integral_pair : ∀ i j (x y : B), integral i j (x • D R B y) = φ i x * (φ j y - φ i y)

theorem smallPrimitive {J : Type*} (f : J → B →ₐ[R] A)
    (h : ∀ i j k (x y : B), (f j x - f i x) * (f k y - f j y) = 0)
    (hd : ∀ i j (x y : B), (f j x - f i x) • D R A (f j y - f i y) = 0)
    (w : Ω[B⁄R]) (hw : ∀ v : Ω[B⁄R], ∃ c : B, c • w = v) :
    Nonempty (SmallSystem f) := by
  choose F hF sF using fun i => smallPull (f i)
  choose G hG sG using fun i j => smallIntegral (f i) (f j) (by
    intro x y
    simpa only [← neg_sub (f j y) (f i y),mul_neg,neg_eq_zero] using h i j i x y)
  refine ⟨⟨⟨f,F,G,hF,?_,hG,?_⟩,rfl,?_,?_⟩⟩
  · intro i j v
    refine kahler_add_ext ((D R A).toLinearMap.comp (G i j)) (F j - F i) ?_ v
    intro x y
    change D R A (G i j (x • D R B y)) = F j (x • D R B y) - F i (x • D R B y)
    have symm : G i j (D R B y) • F i (D R B x) = G i j (D R B x) • F i (D R B y) := by
      obtain ⟨a,ha⟩ := hw (D R B x)
      obtain ⟨b,hb⟩ := hw (D R B y)
      rw [← ha,← hb,sG,sG,sF,sF,smul_smul,smul_smul]
      congr 1
      ring
    have e := hd i j x y
    rw [map_sub,smul_sub,sub_eq_zero] at e
    rw [sG,Derivation.leibniz,← hF i x,symm,hG,hG,hF,sF,sF,hF,hF,map_sub,← e,sub_smul]
    module
  · intro i j k v
    refine kahler_add_ext (G i k) (G i j + G j k) ?_ v
    intro x y
    rw [LinearMap.add_apply,sG,sG,sG,hG,hG,hG]
    linear_combination -h i j k x y
  · intro i x y
    change F i (x • D R B y) = _
    rw [sF,hF]
  · intro i j x y
    change G i j (x • D R B y) = _
    rw [sG,hG]

theorem smallWeierstrass {J : Type*} (f : J → B →ₐ[R] A)
    (π : R) (hp : π * π = 0) (hf : ∀ i j x, ∃ a : A, f j x - f i x = algebraMap R A π * a)
    (W : WeierstrassCurve.Affine R) [W.IsElliptic] {x y : B}
    (he : (W.map (algebraMap R B)).Equation x y)
    (gen : ∀ z : B, ∃ t ∈ Algebra.adjoin R ({x,y} : Set B),
      IsUnit t ∧ z*t ∈ Algebra.adjoin R ({x,y} : Set B)) :
    Nonempty (SmallSystem f) := by
  obtain ⟨w,hw⟩ := kahler_cyclic_of_pair R x y gen
    (smooth_partials_coprime _ he) (weierstrass_differential W he)
  have hπ : algebraMap R A π * algebraMap R A π = 0 := by rw [← map_mul,hp,map_zero]
  refine smallPrimitive f ?_ ?_ w hw
  · intro i j k s t
    obtain ⟨a,ha⟩ := hf i j s
    obtain ⟨b,hb⟩ := hf j k t
    rw [ha,hb,mul_mul_mul_comm,hπ,zero_mul]
  · intro i j s t
    obtain ⟨a,ha⟩ := hf i j s
    obtain ⟨b,hb⟩ := hf i j t
    rw [ha,hb,Derivation.leibniz,Derivation.map_algebraMap,smul_zero,add_zero,smul_smul,
      mul_right_comm,hπ,zero_mul,zero_smul]

end Q484.Crystal
