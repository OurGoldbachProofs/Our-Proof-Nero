import Q484.Curve.StollVerticalResidual
import Q484.Curve.StollSplit
import Q484.Curve.StollForget

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Spread Q484.Local MvPolynomial
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {k K : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    [NontriviallyNormedField K] [CharZero K] [CompleteSpace K] [Algebra k K] [IsAlgClosed K]
    {n r : ℕ} {A : AbelianVariety k} {g : Fin r → A.points}

theorem stoll_lift_actual (main : allPlacesAbelianLogarithm)
    (D : A.parameters (Fin n)) (hg : A.goodParameters D) (F : FamilyGeometry A g)
    (Γ : AddSubgroup A.points) (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    (hd : Dense {z : K | IsAlgebraic ℚ_[p] z})
    (L : A.points →+ (Fin n → K)) (hL : A.normalizedLog p D L)
    (x : Fin F.d → K) (hx : AlgebraicIndependent k x)
    (eq : ∀ i j, aeval x (stollMatrix D F i j) = L (g j) i)
    (hs : columnsAt (stollMatrix D F) x = Submodule.span K (L '' (Γ : Set A.points)))
    (m : ℕ) (P : F.B.points) (hm : 0 < m) (hP : mapPoints F.B F.P F.f P = m • F.point)
    (dense : F.B.cyclicDense P)
    (split : ∀ (R : AbelianVariety k) (u : R.variety ⟶ F.B.variety) [IsMonHom u],
      Function.Surjective (mapPoints R F.B u) →
      ∃ (s : F.B.variety ⟶ R.variety) (_ : IsMonHom s) (t : ℕ), 0 < t ∧ s ≫ u = F.B.multiplication (t : ℤ))
    (H : StollSubgroups A → AbelianVariety k)
    (inc : ∀ i, (H i).variety ⟶ A.variety) [∀ i, IsMonHom (inc i)] [∀ i, IsClosedImmersion (inc i).left]
    (rep : ∀ i, subgroupPoints (H i) A (inc i) = i.val)
    (Y : AbelianVariety k) (π : A.variety ⟶ Y.variety) [IsMonHom π]
    (kill : ∀ i, (∀ v ∈ subgroupLie (H i) A (inc i) D, algebraMap k K ∘ v ∈ columnsAt (stollMatrix D F) x) →
      subgroupPoints (H i) A (inc i) ≤ (mapPoints A Y π).ker) :
    ∀ y ∈ mapPoints A Y π '' logPreimage Γ L K,
      ∃ (f : F.B.variety ⟶ Y.variety) (_ : IsMonHom f) (t : ℕ), 0 < t ∧ mapPoints F.B Y f P = t • y := by
  rintro _ ⟨a,ha,rfl⟩
  obtain ⟨R⟩ := family_geometry A (fun j : Option (Fin r) => j.elim a g)
  obtain ⟨u,mu,sur,coord,z,b,hb,hz,hlast⟩ := stoll_forget F a R m P hm hP dense
  obtain ⟨s,ms,t,ht,e⟩ := split R.B u sur
  obtain ⟨d,md,zero,rel⟩ := stoll_split R.B F.B u s t e
  obtain ⟨onto,_,N,v,hv,base,extra,param⟩ := stoll_augmented_data main D hg F Γ p hd L hL x hx eq hs a ha R
  have inside := vertical_of_augmented_parameters (stollMatrix D F) hx N hv base extra
    (stollAugmentedSpace D F a R) _ onto (stoll_vertical_residual D F a R u coord d zero) param
  have vanish := stoll_kill_image p A R.B Y D H inc rep π _ kill (d ≫ R.f ≫ R.π none) inside z
  let last := R.f ≫ R.π none
  have hzero : mapPoints A Y π (mapPoints R.B A last (mapPoints R.B R.B d z)) = 0 := by
    have h : mapPoints R.B A last (mapPoints R.B R.B d z) = mapPoints R.B A (d ≫ last) z :=
      congrArg Additive.ofMul (Category.assoc z.toMul d last)
    rw [h]
    exact vanish
  have he := congrArg ((mapPoints A Y π).comp (mapPoints R.B A last)) (rel z)
  change mapPoints A Y π (mapPoints R.B A last (_ + _)) = mapPoints A Y π (mapPoints R.B A last (t • z)) at he
  change mapPoints R.B A last z = b • (m • a) at hlast
  rw [map_add,map_add,hzero,zero_add,hz] at he
  have final : mapPoints A Y π (mapPoints R.B A last (mapPoints F.B R.B s (b • P))) =
      t • (b • (m • mapPoints A Y π a)) := by
    rw [he,map_nsmul,hlast,map_nsmul,map_nsmul,map_nsmul]
  have mb : IsMonHom (F.B.multiplication (b : ℤ)) := by
    apply isMonHom_of_additive
    intro T v w
    rw [F.B.multiplication_apply,F.B.multiplication_apply,F.B.multiplication_apply,smul_add]
    rfl
  refine ⟨F.B.multiplication (b : ℤ) ≫ s ≫ last ≫ π,inferInstance,t * (b * m),
    Nat.mul_pos ht (Nat.mul_pos hb hm),?_⟩
  rw [mul_smul,mul_smul,← final]
  apply Additive.toMul.injective
  change P.toMul ≫ F.B.multiplication (b : ℤ) ≫ s ≫ last ≫ π =
    (((b • P).toMul ≫ s) ≫ last) ≫ π
  rw [← Category.assoc P.toMul,F.B.multiplication_apply,natCast_zsmul]
  simp only [last,Category.assoc]

end Q484.Curve



