import Q484.Signed.SelmerPowerSeries
import Q484.Signed.SelmerStrictExact
import Q484.Signed.CyclotomicSigned

namespace Q484.Signed
open scoped PowerSeries.WithPiTopology
local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

variable {G M H J : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction G M] [ContinuousSMul G M]
    [AddCommGroup H] [AddCommGroup J] {p : ℕ} [Fact p.Prime] [Module (PowerSeries ℤ_[p]) J]
    (N : Subgroup G) [N.Normal] (A : AddSubgroup (N → M))
    (locInf : (N → M) → H)
    (tate : J →+ H →+ AddCircle (1 : ℚ))
    (col : J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p])
    (hloc : ∀ a b, a ∈ signedCocycles N M → b ∈ signedCocycles N M →
      locInf (a + b) = locInf a + locInf b)
    (γ : G) (u : (PowerSeries ℤ_[p])ˣ)
    (cov : ∀ b : N → M, b ∈ signedCocycles N M →
      ∀ j : J, tate j (locInf (fun n : N => γ • b (signedConj N γ n))) =
        tate (u.val • j) (locInf b))

include cov in
theorem cyclotomicStrictStable (perfect : Function.Surjective tate) :
    ∀ x, x ∈ selmerStrictGroup (cyclotomicAway N A) locInf hloc ↔
      cyclotomicConj N M γ x ∈ selmerStrictGroup (cyclotomicAway N A) locInf hloc := by
  have eq : selmerStrictGroup (cyclotomicAway N A) locInf hloc =
      selmerSignedGroup (cyclotomicAway N A) locInf tate
        (0 : J →ₗ[PowerSeries ℤ_[p]] PowerSeries ℤ_[p]) hloc := by
    refine le_antisymm (selmerStrict_le _ _ _ _ _) ?_
    rintro _ ⟨b,hb,rfl⟩
    refine ⟨b,⟨hb.1,hb.2.1,?_⟩,rfl⟩
    apply CharacterModule.eq_zero_of_character_apply
    intro χ
    obtain ⟨j,hj⟩ := perfect χ
    change χ (locInf b) = 0
    rw [← hj]
    exact hb.2.2 ⟨j,rfl⟩
  rw [eq]
  exact cyclotomic_signed_stable N A locInf tate 0 hloc γ u cov

theorem cyclotomicLocalLinear (hz : ∀ m, locInf (signedCoboundary N M m) = 0)
    (hu : u.val * (PowerSeries.X + 1) = 1)
    (cont : ∀ (z : J) (h : H), Continuous (fun r : PowerSeries ℤ_[p] => tate (r • z) h)) :
    let B := selmerSignedGroup (cyclotomicAway N A) locInf tate col hloc
    let σ := cyclotomicStableEquiv (cyclotomicConj N M γ) B
      (cyclotomic_signed_stable N A locInf tate col hloc γ u cov)
    let loc := selmerStrictLoc (cyclotomicAway N A) locInf hloc tate col hz
    ∀ [Module (PowerSeries ℤ_[p]) (KummerChar B)]
      (pair : ∀ (χ : KummerChar B) b,
        ((PowerSeries.X : PowerSeries ℤ_[p]) • χ) (σ b) + χ (σ b) = χ b)
      (contB : ∀ (χ : KummerChar B) b, Continuous (fun r : PowerSeries ℤ_[p] => (r • χ) b))
      (r : PowerSeries ℤ_[p]) (z : J),
      kummerPull loc (tate (r • z)) = r • kummerPull loc (tate z) := by
  intro B σ loc _ pair contB
  let f := (kummerPull loc).comp tate
  refine selmerPowerSeriesLinear p f (fun z b => cont z (loc b)) contB ?_
  intro z
  apply AddMonoidHom.ext
  intro x
  obtain ⟨b,rfl⟩ := σ.surjective x
  refine add_right_cancel (show _ + f z (σ b) = _ + f z (σ b) from ?_)
  refine Eq.trans ?_ (pair (f z) b).symm
  obtain ⟨a,ha,he⟩ := b.property
  have ev : loc b = locInf a :=
    selmerStrictLoc_apply _ locInf hloc tate col hz b a ha.1 he
  have ev' : loc (σ b) = locInf (fun n : N => γ • a (signedConj N γ n)) :=
    selmerStrictLoc_apply _ locInf hloc tate col hz (σ b) _
      (signed_conj_cocycle N γ a ha.1) (congrArg (cyclotomicConj N M γ) he)
  change tate ((PowerSeries.X : PowerSeries ℤ_[p]) • z) (loc (σ b)) +
    tate z (loc (σ b)) = tate z (loc b)
  rw [ev',ev,cov a ha.1,cov a ha.1,← AddMonoidHom.add_apply,← map_add,
    ← smul_add]
  have h : (PowerSeries.X : PowerSeries ℤ_[p]) • z + z = (PowerSeries.X + 1 : PowerSeries ℤ_[p]) • z := by
    rw [add_smul,one_smul]
  rw [h,← mul_smul,hu,one_smul]

end Q484.Signed
