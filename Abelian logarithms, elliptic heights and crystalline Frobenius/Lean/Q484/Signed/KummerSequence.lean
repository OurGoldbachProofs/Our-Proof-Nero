import Q484.Signed.KummerSha
import Q484.Signed.KummerPlaces

namespace Q484.Signed
open scoped TensorProduct

theorem kummerSequence {p : ℕ} [Fact p.Prime] {G M P E ι : Type*} [Group G]
    [AddCommGroup M] [DistribMulAction G M] [AddCommGroup P] [AddCommGroup E]
    [DistribMulAction G E] [TopologicalSpace G] [CompactSpace G]
    [TopologicalSpace M] [DiscreteTopology M] [TopologicalSpace E]
    [DiscreteTopology E] [ContinuousSMul G E]
    (S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range))
    (A : AddSubgroup ((G → E) ⧸ (signedCoboundary G E).range))
    (tors : M →+ E) (point : P →+ E)
    (tors_inj : Function.Injective tors) (point_inj : Function.Injective point)
    (equivariant : ∀ (g : G) m, tors (g • m) = g • tors m)
    (primary : ∀ y : E, y ∈ tors.range ↔ ∃ n : ℕ, p ^ n • y = 0)
    (rational : ∀ y : E, y ∈ point.range ↔ ∀ g : G, g • y = y)
    (divideAll : ∀ (n : ℕ) (z : E), ∃ y : E, p ^ n • y = z)
    {D : ι → Type*} [∀ v, Group (D v)] {L : ι → Type*} [∀ v, AddCommGroup (L v)]
    [∀ v, DistribMulAction (D v) (L v)]
    (res : ∀ v, D v →* G) (inc : ∀ v, E →+ L v)
    (equiv : ∀ v (g : D v) x, inc v (res v g • x) = g • inc v x)
    (hS : ∀ b : G → M, QuotientAddGroup.mk b ∈ S ↔
      Continuous b ∧ (∀ g h : G, b (g*h) = b g + g • b h) ∧
        kummerLocallyTrivial res inc (fun g => tors (b g)))
    (hA : ∀ c : G → E, QuotientAddGroup.mk c ∈ A ↔
      Continuous c ∧ (∀ g h : G, c (g*h) = c g + g • c h) ∧
        kummerLocallyTrivial res inc c ∧
        ∃ (n : ℕ) (z : E), ∀ g : G, p ^ n • c g = g • z - z) :
    ∃ (f : (P ⊗[ℤ] kummerPrimary p) →+ S) (g : S →+ A), Function.Injective f ∧
      Function.Exact f g ∧ Function.Surjective g := by
  classical
  let K : KummerDivision p G M P E S :=
    { tors := tors
      point := point
      tors_inj := tors_inj
      point_inj := point_inj
      equivariant := equivariant
      primary := primary
      rational := rational
      divide := fun n x => divideAll n (point x)
      local_mem := by
        intro n x y c _ hc
        apply (hS c).mpr
        refine ⟨?_, ?_, kummerLocallyTrivial_division res inc equiv _ y hc⟩
        · have hact : Continuous (fun g : G => g • y) := continuous_id.smul continuous_const
          have hi : Continuous (fun z : E => Function.invFun tors (z - y)) :=
            continuous_of_discreteTopology
          have he : c = (fun z : E => Function.invFun tors (z-y)) ∘ (fun g : G => g • y) := by
            funext g
            change c g = Function.invFun tors (g • y - y)
            rw [← hc]
            exact (Function.leftInverse_invFun tors_inj (c g)).symm
          rw [he]
          exact hi.comp hact
        · intro g h
          apply tors_inj
          rw [map_add, equivariant, hc, hc, hc, mul_smul, smul_sub]
          abel }
  obtain ⟨f, g, hf, hex, hg, _⟩ := K.exact_sha A (kummerLocallyTrivial res inc)
    (kummerLocallyTrivial_sub res inc equiv) hS hA divideAll
  exact ⟨f, g, hf, hex, hg⟩

end Q484.Signed
