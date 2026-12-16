import Q484.Local.TranslateGerm
import Mathlib

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Local
noncomputable section

private theorem localizedDual {K R S : Type*} [Field K] [CommRing R] [CommRing S]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S]
    (a : S →+* K) (b : R →+* K) (ha : ∀ r, a (algebraMap R S r) = b r)
    (D : R →+ K) (h1 : D 1 = 0)
    (hl : ∀ x y, D (x*y) = b x * D y + D x * b y) :
    ∃ φ : S →+* DualNumber K, (∀ s, (φ s).fst = a s) ∧
      ∀ r, (φ (algebraMap R S r)).snd = D r := by
  let d : R →+* DualNumber K :=
    { toFun := fun r => (b r, D r)
      map_zero' := TrivSqZeroExt.ext (map_zero b) (map_zero D)
      map_one' := TrivSqZeroExt.ext (map_one b) h1
      map_add' := fun x y => TrivSqZeroExt.ext (map_add b x y) (map_add D x y)
      map_mul' := fun x y => TrivSqZeroExt.ext (map_mul b x y) (hl x y) }
  have hu : ∀ m : M, IsUnit (d m) := by
    intro m
    apply TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr
    change IsUnit (b m)
    rw [← ha]
    exact (IsLocalization.map_units S m).map a
  let φ : S →+* DualNumber K := IsLocalization.lift hu
  have hφ (r : R) : φ (algebraMap R S r) = d r := IsLocalization.lift_eq hu r
  have h : (TrivSqZeroExt.fstHom K K K).toRingHom.comp φ = a := by
    apply IsLocalization.ringHom_ext M
    apply RingHom.ext
    intro r
    change (φ (algebraMap R S r)).fst = a (algebraMap R S r)
    rw [hφ, ha]
    rfl
  refine ⟨φ, fun s => DFunLike.congr_fun h s, fun r => ?_⟩
  rw [hφ]
  rfl

attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm chartAlgebra
variable {K : Type*} [NormedField K] {ρ : Type*} [Fintype ρ]
    {A : Over (Spec (.of K))} [GrpObj A] {e : fieldSource K ⟶ A}
    (C : RegularChart A e ρ)

set_option maxHeartbeats 800000 in
theorem sectionTangent (hU : IsAffineOpen C.U)
    (D : Γ(A.left,C.U) →+ K) (hc : ∀ a, D (chartConstants C a) = 0)
    (hl : ∀ f g, D (f*g) = chartEvaluation C e C.he f * D g + D f * chartEvaluation C e C.he g) :
    ∃ v : lieSpace A e, ∀ f : Γ(A.left,C.U),
      Lie.eval A e v (A.left.presheaf.germ C.U (pointSupport A e) C.he f) = D f := by
  let x : C.U := ⟨pointSupport A e, C.he⟩
  letI : Algebra Γ(A.left,C.U) (Lie.localRing A e) :=
    TopCat.Presheaf.algebra_section_stalk A.left.presheaf x
  let M := (hU.primeIdealOf x).asIdeal.primeCompl
  letI : IsLocalization M (Lie.localRing A e) := hU.isLocalization_stalk x
  have h1 : D 1 = 0 := by simpa using hc 1
  obtain ⟨φ,hfst,hsnd⟩ := localizedDual M (Lie.augmentation A e)
    (chartEvaluation C e C.he).toRingHom (fun f => germ_augmentation_section C.U C.he f)
    D h1 hl
  have hg (a : K) : algebraMap Γ(A.left,C.U) (Lie.localRing A e) (chartConstants C a) =
      Lie.constants A e a := by
    have hh : A.hom.appLE ⊤ C.U (by simp) ≫
        A.left.presheaf.germ C.U (pointSupport A e) C.he =
        A.hom.appTop ≫ A.left.presheaf.germ ⊤ (pointSupport A e) trivial := by
      simp only [Scheme.Hom.appLE, Category.assoc, TopCat.Presheaf.germ_res]
      rfl
    exact congrArg (fun u : Γ(Spec (.of K), ⊤) ⟶ Lie.localRing A e =>
      u ((Scheme.ΓSpecIso (.of K)).inv a)) hh
  have hs (a : K) : (φ (Lie.constants A e a)).snd = 0 := by
    rw [← hg, hsnd, hc]
  have hf (a : K) : (φ (Lie.constants A e a)).fst = a := by
    rw [hfst, ← hg]
    exact (germ_augmentation_section C.U C.he (chartConstants C a)).trans
      (chartConstants_value C e C.he a)
  let v : Derivation K (Lie.localRing A e) K :=
    { toFun := fun s => (φ s).snd
      map_add' := fun s t => by rw [map_add]; rfl
      map_smul' := fun a s => by
        change (φ (Lie.constants A e a * s)).snd = a * (φ s).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, hs, hf]
        change a * (φ s).snd + 0 * (φ s).fst = _
        rw [zero_mul, add_zero]
      map_one_eq_zero' := by change (φ 1).snd = 0; rw [map_one]; rfl
      leibniz' := fun s t => by
        change (φ (s*t)).snd = Lie.augmentation A e s * (φ t).snd +
          Lie.augmentation A e t * (φ s).snd
        rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst, mul_comm (Lie.augmentation A e t)]
        rfl }
  exact ⟨v, hsnd⟩

theorem sectionTangent_derivation (hU : IsAffineOpen C.U)
    [Module Γ(A.left,C.U) K]
    (heval : ∀ f : Γ(A.left,C.U), ∀ b : K, f • b = chartEvaluation C e C.he f * b)
    (D : Derivation K Γ(A.left,C.U) K) :
    ∃ v : lieSpace A e, ∀ f : Γ(A.left,C.U),
      Lie.eval A e v (A.left.presheaf.germ C.U (pointSupport A e) C.he f) = D f := by
  apply sectionTangent C hU D.toLinearMap.toAddMonoidHom (fun a => D.map_algebraMap a)
  intro f g
  change D (f*g) = chartEvaluation C e C.he f * D g + D f * chartEvaluation C e C.he g
  rw [D.leibniz, heval, heval, mul_comm (chartEvaluation C e C.he g)]
end
end Q484.Local


