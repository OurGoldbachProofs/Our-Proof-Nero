import Q484.Stopping.MovingTests
import Q484.Stopping.Stability
import Q484.Stopping.ModMovement
import Q484.JointCrystal.Intersection
import Q484.JointCrystal.PrimeLoss

namespace Q484.JointCrystal
open Q484.Stopping Finset
open scoped Classical

theorem stable_majority {I G : Type} [Fintype I] [DecidableEq I] [Group G] [Fintype G]
    {K V : I → Type} [∀ i, Field (K i)] [∀ i, Fintype (K i)]
    [∀ i, AddCommGroup (V i)] [∀ i, Module (K i) (V i)] [∀ i, Finite (V i)]
    [∀ i, FiniteDimensional (K i) (V i)]
    (W B : ∀ i, Submodule (K i) (V i)) [∀ i, Fintype (B i →ₗ[K i] W i)]
    (h : ∀ i, IsCompl (W i) (B i)) (ρ : ∀ i, G →* (V i ≃ₗ[K i] V i))
    (hne : 0 < Fintype.card I)
    {r k : ℕ} {b x c a D : ℝ} (size : 8 * (r * k) ≤ Fintype.card I)
    (low : ∀ i, b ≤ 1 / (Fintype.card (K i) : ℝ))
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (hx : x ≤ k * b)
    (budget : c * D ^ (-a / 2) ≤ (x / 2) ^ r)
    (upper : ∀ z : ∀ i, B i →ₗ[K i] W i,
      3 * (Fintype.card (∀ i, B i →ₗ[K i] W i) *
        (univ.filter (fun g => complementEvent W B h ρ r g z)).card) <
      Fintype.card G * successThreshold c a D (Fintype.card (∀ i, B i →ₗ[K i] W i))) :
    ∃ S : Finset I, Fintype.card I < 2 * S.card ∧
      ∀ i ∈ S, ∀ g : G, ∀ y ∈ W i, ρ i g y ∈ W i := by
  let t := univ.filter (fun i => ∃ g, movesAt W ρ g i)
  have few : 2 * t.card < Fintype.card I := by
    by_contra! ha
    obtain ⟨u, hu, half, hit⟩ := moving_tests W B h ρ t
      (Finset.card_pos.mp (by omega)) ha (fun _ h => (mem_filter.mp h).2)
      size low h0 h1 hx budget
    obtain ⟨z, _, hz⟩ := common_complement_count univ u univ _
      (movesAt W ρ) (complementEvent W B h ρ r) hu univ_nonempty half hit
    exact (not_lt_of_ge (by simpa only [card_univ] using hz)) (upper z)
  refine ⟨univ \ t, ?_, ?_⟩
  · rw [card_sdiff_of_subset (subset_univ _), card_univ]
    omega
  intro i hi g y hy
  have eq : (W i).map (ρ i g).toLinearMap = W i := by
    by_contra hn
    exact (mem_sdiff.mp hi).2 (mem_filter.mpr ⟨mem_univ i, g, hn⟩)
  rw [← eq]
  exact ⟨y, hy, rfl⟩

theorem reduced_equations_outside_minor {I : Type} [Fintype I] [DecidableEq I]
    (F : Set (I → ℤ)) (b c : ℕ) (hc : Fintype.card I ≤ 2^c)
    (hf : ∀ f ∈ F, ∀ i, |f i| ≤ (2:ℤ)^b) :
    ∃ d : ℤ, d ≠ 0 ∧ d.natAbs ≤ 2^((c+b)*Fintype.card I) ∧
      ∀ p : ℕ, ∀ [Fact p.Prime], (d : ZMod p) ≠ 0 →
      reducedEquationLattice p F = equationSpace (ZMod p) F := by
  let A : Matrix F I ℤ := Matrix.of fun f i => f.val i
  obtain ⟨d,v,hd,hb,_,span⟩ := matrix_intersection_size A b c hc
    (fun f i => hf _ f.property i)
  refine ⟨d,hd,hb,?_⟩
  intro p _ hp
  apply le_antisymm
  · rintro _ ⟨w,hw,rfl⟩
    rw [equationSpace_iff]
    intro f h
    rw [integralForm_int_cast, hw f h, Int.cast_zero]
  have sub : Submodule.span (ZMod p) (Set.range (fun j i => (v j i : ZMod p))) ≤
      reducedEquationLattice p F := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j,rfl⟩
    refine ⟨v j,?_,rfl⟩
    intro f h
    have hq := (span ℚ (by exact_mod_cast hd) (fun i => (v j i : ℚ))).mp
      (Submodule.subset_span ⟨j,rfl⟩) ⟨f,h⟩
    change ∑ i, (f i : ℚ) * (v j i : ℚ) = 0 at hq
    exact_mod_cast hq
  intro x hx
  apply sub
  apply (span _ hp x).mpr
  intro f
  exact (equationSpace_iff _ _ _).mp hx f.val f.property

end Q484.JointCrystal
