import Q484.Signed.CyclotomicAwayLocal
import Q484.Signed.CyclotomicAway

namespace Q484.Signed

/-- Identify the geometric local condition on every conjugate with the
usual condition of vanishing in H¹ of the primary torsion module. -/
theorem cyclotomic_away_strict (p : ℕ) {G M ι : Type*} [Group G]
    [TopologicalSpace G] [AddCommGroup M] [DistribMulAction G M]
    [TopologicalSpace M] [DiscreteTopology M]
    {D : ι → Type*} [∀ v, Group (D v)] {L : ι → Type*} [∀ v, AddCommGroup (L v)]
    [∀ v, DistribMulAction (D v) (L v)]
    (N : Subgroup G) [N.Normal] [CompactSpace N] (vp : ι)
    (res : ∀ v, D v →* G) (inc : ∀ v, M →+ L v)
    (localField : ∀ v : {v : ι // v ≠ vp}, ∀ x : L v.val,
      (∀ g : N.comap (res v.val), g.val • x = x) →
      ∃ P : AddSubgroup (L v.val), x ∈ P ∧
        (∀ y : P, ∀ g : N.comap (res v.val), g.val • y.val = y.val) ∧
        ∃ H : AddSubgroup P, Finite (P ⧸ H) ∧ Function.Surjective (fun z : H => p • z))
    (b : N → M) (cont : Continuous b) (torsion : ∀ g, ∃ n : ℕ, p ^ n • b g = 0) :
    b ∈ cyclotomicAway N (selmerAwayGroup N vp res inc) ↔
    ∀ s : G, ∀ v : {v : ι // v ≠ vp}, ∃ z : galoisPrimary p (L v.val),
      ∀ g : N.comap (res v.val),
        inc v.val (s • b (signedConj N s (selmerAwayRes N vp res v g))) =
          g.val • z.val - z.val := by
  obtain ⟨n,hn⟩ := cyclotomic_bound p b cont torsion
  change (∀ s : G, ∀ v : {v : ι // v ≠ vp}, ∃ x : L v.val,
    ∀ g : N.comap (res v.val),
      inc v.val (s • b (signedConj N s (selmerAwayRes N vp res v g))) =
        g.val • x - x) ↔ _
  refine forall_congr' (fun s => forall_congr' (fun v => ?_))
  refine cyclotomic_away_primary (D := ↥(N.comap (res v.val))) p
    (fun g => inc v.val (s • b (signedConj N s (selmerAwayRes N vp res v g)))) n ?_ ?_
  · intro g
    rw [← map_nsmul,smul_comm (p^n) s,hn,smul_zero,map_zero]
  · intro x hx
    obtain ⟨P,hm,hfix,H,hfin,hp⟩ := localField v x hx
    letI := hfin
    obtain ⟨y,k,hk⟩ := cyclotomic_away_div p H hp ⟨x,hm⟩ n
    exact ⟨y.val,hfix y,k,congrArg Subtype.val hk⟩

end Q484.Signed
