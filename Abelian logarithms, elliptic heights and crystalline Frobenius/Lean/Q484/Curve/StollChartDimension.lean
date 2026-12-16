import Q484.Curve.LogSpanActual
import Q484.Curve.StollChart
import Q484.Curve.StollSchemeGGK
import Q484.Geometry.AmbientLog

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Filter Topology Q484.Geometry Q484.Local Q484.Rank Module
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology schemePointZariski pointZariski Lie.localAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1900000

variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] [Algebra.IsAlgebraic ℚ k]
    {L : Type} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra k L]

theorem stoll_chart_axis (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (A : AbelianVariety k) {d : ℕ} (C : A.parameters (Fin d)) (good : A.goodParameters C)
    (j : Fin d) :
    ∀ᶠ n : ℕ in atTop, ∃ x : A.points,
      A.parameterValues (L := L) C x = (p : L)^n • (Pi.single j 1 : Fin d → L) := by
  let E := A.trivialExtension
  letI : TopologicalSpace (E.ambientPoints L) := fieldPointTopology L E.total
  obtain ⟨_,ultra,hc,_⟩ := local_norm p L
  obtain ⟨s,hs,hs0,_,hts,_,_⟩ := ambientInverse p E C ultra (A.trivial_goodParameters C good)
  have ts : Tendsto s (𝓝 0) (𝓝 0) := by simpa only [hs0] using hs.tendsto
  let v := (Pi.single j 1 : Fin d → L)
  have lim : Tendsto (fun n : ℕ => (p : L)^n • v) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hc).smul
      (tendsto_const_nhds (x := v))
  have lift := algebraic_inverse (L := L) E C (A.trivial_goodParameters C good)
  filter_upwards [lim.eventually hts,(ts.comp lim).eventually lift] with n he hl
  change E.ambientCoord C (s ((p : L)^n • v)) = _ at he
  obtain ⟨y,hy⟩ := hl (by
    intro i
    change E.ambientCoord C (s ((p : L)^n • v)) i ∈ _
    rw [he]
    refine ⟨(p : k)^n * (Pi.single j (1 : k) : Fin d → k) i,?_⟩
    by_cases hij : i = j <;> simp [v,Pi.single_apply,hij])
  refine ⟨y,?_⟩
  exact (E.ambientCoord_extend C y (L := L)).symm.trans
    ((congrArg (E.ambientCoord C) hy).trans he)

theorem stoll_chart_zero_closed (L : Type) [NontriviallyNormedField L] [CharZero L] [Algebra k L]
    (A : AbelianVariety k) {d : ℕ} (C : A.parameters (Fin d)) (j : Fin d) :
    IsClosed {x : A.points | A.parameterValues (L := L) C x j = 0} := by
  let s := fun x : A.points => pointSupport A.variety x.toMul
  have hs : Topology.IsInducing s := ⟨rfl⟩
  have eq : {x : A.points | A.parameterValues (L := L) C x j = 0} =
      (s ⁻¹' (A.variety.left.basicOpen (C.coord j) : Set A.variety.left))ᶜ := by
    ext x
    change A.parameterValues (L := L) C x j = 0 ↔
      pointSupport A.variety x.toMul ∉ A.variety.left.basicOpen (C.coord j)
    by_cases hx : pointSupport A.variety x.toMul ∈ C.U
    · rw [AbelianVariety.parameterValues,dite_eq_left hx]
      have sur : Function.Surjective (stollResidue A.variety x.toMul).toRingHom := fun a =>
        ⟨algebraMap k (stollStalk A.variety x.toMul) a,(stollResidue A.variety x.toMul).commutes a⟩
      letI := IsLocalHom.of_surjective (stollResidue A.variety x.toMul).toRingHom sur
      rw [A.variety.left.mem_basicOpen _ _ hx,← isUnit_map_iff (stollResidue A.variety x.toMul).toRingHom,
        isUnit_iff_ne_zero,not_not]
      change algebraMap k L (sectionValue C.U (C.coord j) x.toMul.left hx) = 0 ↔
        Lie.augmentation A.variety x.toMul _ = 0
      rw [stoll_augmentation_section,map_eq_zero]
    · rw [AbelianVariety.parameterValues,dite_eq_right hx]
      exact iff_of_true rfl (fun h => hx (A.variety.left.basicOpen_le _ h))
  rw [eq]
  exact ((A.variety.left.basicOpen (C.coord j)).isOpen.preimage hs.continuous).isClosed_compl

theorem stoll_lie_large_closed (L : Type) [NontriviallyNormedField L] [CharZero L]
    [CompleteSpace L] [Algebra k L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (A : AbelianVariety k) (h : 1 < finrank k (lieSpace A.variety A.origin)) :
    ∃ S : Set A.points, IsClosed S ∧ S ≠ Set.univ ∧ S.Infinite := by
  obtain ⟨d,C,good⟩ := A.exists_goodParameters
  rw [← card_eq_lie_finrank A C good,Fintype.card_fin] at h
  let i : Fin d := ⟨0,by omega⟩
  let j : Fin d := ⟨1,h⟩
  have hij : i ≠ j := by simp [i,j]
  let S := {x : A.points | A.parameterValues (L := L) C x i = 0}
  have hp : 1 < (p : ℕ) := (Fact.out : p.Prime).one_lt
  refine ⟨S,stoll_chart_zero_closed L A C i,?_,?_⟩
  · obtain ⟨n,x,hx⟩ := (stoll_chart_axis (L := L) p A C good i).exists
    intro e
    have hz : A.parameterValues (L := L) C x i = 0 := (show x ∈ S by rw [e]; trivial)
    rw [hx,Pi.smul_apply,Pi.single_eq_same,smul_eq_mul,mul_one] at hz
    exact pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega : p ≠ 0)) hz
  · intro fin
    obtain ⟨N,hN⟩ := eventually_atTop.1 (stoll_chart_axis (L := L) p A C good j)
    have hf := fin.image (fun x => A.parameterValues (L := L) C x j)
    have sub : Set.range (fun n : ℕ => (p : L)^(N+n)) ⊆
        (fun x => A.parameterValues (L := L) C x j) '' S := by
      rintro _ ⟨n,rfl⟩
      obtain ⟨x,hx⟩ := hN (N+n) (by omega)
      refine ⟨x,?_,?_⟩
      · change A.parameterValues (L := L) C x i = 0
        simp [hx,Pi.single_apply,hij]
      · simp [hx]
    apply (Set.infinite_range_of_injective (f := fun n : ℕ => (p : L)^(N+n)) ?_) (hf.subset sub)
    intro a b he
    change (p : L)^(N+a) = (p : L)^(N+b) at he
    have e : p^(N+a) = p^(N+b) := by exact_mod_cast he
    have := (pow_right_strictMono₀ hp).injective e
    omega

end Q484.Curve

