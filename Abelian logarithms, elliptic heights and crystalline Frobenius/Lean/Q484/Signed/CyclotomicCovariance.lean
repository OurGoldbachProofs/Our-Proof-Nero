import Q484.Signed.CyclotomicLayerTate
import Q484.Signed.CyclotomicRepresentatives
import Q484.Signed.CyclotomicLayerConj
import Q484.Signed.CyclotomicCocycle
import Q484.Signed.KummerTowerRestriction
import Q484.Signed.KummerLayerSurj
import Q484.Signed.KummerCocycles

namespace Q484.Signed

theorem cyclotomic_covariance (p : ℕ) [Fact p.Prime] {D : Type*} [Group D]
    [TopologicalSpace D] [CompactSpace D] [ContinuousMul D] [T2Space D]
    [TotallyDisconnectedSpace D] (tower : ℕ → Subgroup D) [∀ n, (tower n).Normal]
    (L : Type*) [AddCommGroup L] [DistribMulAction D L]
    [TopologicalSpace L] [DiscreteTopology L] [IsTopologicalAddGroup L] [ContinuousSMul D L]
    (hd : Antitone tower) (hc : ∀ i, IsClosed (tower i : Set D))
    {G E : Type*} [Group G] [TopologicalSpace G] [AddCommGroup E] [DistribMulAction G E]
    [TopologicalSpace E] [DiscreteTopology E] [IsTopologicalAddGroup E]
    (N : Subgroup G) [N.Normal] (res : D →* G) (inc : E →+ L)
    (hres : ∀ g : kummerInfinityGroup tower, res g.val ∈ N)
    (hcont : Continuous res) (equiv : ∀ g x, inc (res g • x) = g • inc x) :
    letI := galoisPrimaryAction p E G
    let loc := kummerTowerRestriction p tower L hd N res inc hres
    let up := kummerLayerUp p tower L hd
    ∀ {J R : Type*} [AddCommGroup J] [SMul R J]
      {V : ℕ → Type*} [∀ n, AddCommGroup (V n)]
      (down : ∀ n, V (n+1) →+ V n) (proj : ∀ n, J →+ V n)
      (f : ∀ n, V n →+ kummerLayer p tower L n →+ ZMod (p ^ n))
      (adj : ∀ n t u, f (n+1) t (up n (n+1) (Nat.le_succ n) u) =
        ↑(p * (f n (down n t) u).val))
      (compat : ∀ n j, down n (proj (n+1) j) = proj n j)
      (γ : D) (a : R),
      (∀ n j u, f n (proj n j) (cyclotomicLayerConj p tower L γ n u) =
        f n (proj n (a • j)) u) →
      ∀ b : N → galoisPrimary p E, b ∈ signedCocycles N (galoisPrimary p E) →
      ∀ j, (selmerSignedPairing p up down proj f adj compat).choose j
        (loc (fun k => res γ • b (signedConj N (res γ) k))) =
        (selmerSignedPairing p up down proj f adj compat).choose (a • j) (loc b) := by
  intro loc up J R _ _ V _ down proj f adj compat γ a pair b hb
  obtain ⟨n,c,hn,hb',hγ⟩ := cyclotomic_representatives p tower L hd hc N res inc hres
    hcont equiv γ b hb
  rw [← cyclotomicLayerConj_repr p tower L γ n c hn] at hγ
  exact cyclotomic_layer_tate p up down proj f adj compat a _ _ n _ _ hb'.symm hγ.symm
    (fun j => pair n j _)

end Q484.Signed
