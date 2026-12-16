import Q484.Signed.KummerCanonical
import Q484.Signed.LocalKummerTate

namespace Q484.Signed
open scoped TensorProduct

variable {G E M ι : Type*} [Group G] [TopologicalSpace G] [CompactSpace G]
    [AddCommGroup E] [ge : DistribMulAction G E] [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
    {D : ι → Type*} [∀ v, Group (D v)] {L : ι → Type*} [∀ v, AddCommGroup (L v)]
    [∀ v, DistribMulAction (D v) (L v)]
    (p : ℕ) (res : ∀ v, D v →* G) (inc : ∀ v, E →+ L v) (tors : M →+ E)

include ge in
theorem kummer_uniform_local_division (ht : ∀ x : M, ∃ k : ℕ, p ^ k • x = 0)
    (c : G → M) (cont : Continuous c)
    (triv : kummerLocallyTrivial res inc (fun g => tors (c g))) :
    ∃ n : ℕ, ∀ v, ∃ x y : L v, (∀ g : D v, g • x = x) ∧ p^n • y = x ∧
      ∀ g : D v, inc v (tors (c (res v g))) = g • y - y := by
  classical
  choose k hk using ht
  let t := (isCompact_range cont).finite_of_discrete.toFinset
  refine ⟨t.sup k,(kummerLocallyTrivial_iff_division res inc (fun g => tors (c g)) (p ^ t.sup k) ?_).mp triv⟩
  intro g
  change p ^ t.sup k • tors (c g) = 0
  have hmem : c g ∈ t := by
    simpa only [t, Set.Finite.mem_toFinset] using (show c g ∈ Set.range c from ⟨g,rfl⟩)
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (show k (c g) ≤ t.sup k from Finset.le_sup hmem)
  rw [← map_nsmul,hl,pow_add,mul_comm,mul_smul,hk,smul_zero,map_zero]

include ge in
theorem kummer_local_condition [Fact p.Prime]
    (ht : ∀ x : M, ∃ k : ℕ, p ^ k • x = 0) (v : ι)
    {P H : Type*} [AddCommGroup P] [AddCommGroup H]
    (point : P →+ L v) (fixed : ∀ x : L v, (∀ g : D v, g • x = x) → x ∈ point.range)
    (loc : (G → M) → H) (kummer : (P ⊗[ℤ] kummerPrimary p) →+ H)
    (formula : ∀ (c : G → M) (n : ℕ) (x : P) (y : L v), p^n • y = point x →
      (∀ g : D v, inc v (tors (c (res v g))) = g • y - y) →
      loc c = kummer (x ⊗ₜ[ℤ] kummerFraction p n))
    (c : G → M) (cont : Continuous c)
    (triv : kummerLocallyTrivial res inc (fun g => tors (c g))) :
    loc c ∈ kummer.range := by
  obtain ⟨n,h⟩ := kummer_uniform_local_division p res inc tors ht c cont triv
  obtain ⟨x,y,hx,hy,hc⟩ := h v
  obtain ⟨a,rfl⟩ := fixed x hx
  exact ⟨_,(formula c n a y hy hc).symm⟩

end Q484.Signed
