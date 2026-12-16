import Mathlib

namespace Q473Plus.Exact

variable {G B : Type*} [Group G] [Group B] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G]

def residualCore (G : Type*) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] :
    Subgroup G := ⨅ n, (Subgroup.derivedSeries G n).topologicalClosure

theorem coreKillsQuotient (f : G →* B) (surj : Function.Surjective f)
    (op : IsOpen (f.ker : Set G)) :
    residualCore G ≤ f.ker ↔ Group.IsSolvable B := by
  constructor
  · intro h
    let V := fun n => ((Subgroup.derivedSeries G n).topologicalClosure : Set G)
    have dec : Antitone V := fun _ _ hij => Subgroup.topologicalClosure_mono
      (Subgroup.derivedSeries_antitone G hij)
    have ex : ∃ n, V n ⊆ f.ker := by
      refine exists_subset_nhds_of_compactSpace (V := V) (U := (f.ker : Set G))
        (fun i j => ⟨max i j,dec (le_max_left i j),dec (le_max_right i j)⟩)
        (fun _ => isClosed_closure) (op.mem_nhdsSet.mpr ?_)
      exact fun _ hx => h (Subgroup.mem_iInf.mpr (Set.mem_iInter.mp hx))
    obtain ⟨n,hn⟩ := ex
    refine ⟨n,?_⟩
    rw [← Subgroup.map_derivedSeries_eq surj]
    apply bot_unique
    rintro _ ⟨g,hg,rfl⟩
    exact hn (Subgroup.le_topologicalClosure _ hg)
  · rintro ⟨n,hn⟩
    refine (iInf_le (fun k => (Subgroup.derivedSeries G k).topologicalClosure) n).trans ?_
    refine Subgroup.topologicalClosure_minimal _ ?_ (f.ker.isClosed_of_isOpen op)
    intro g hg
    have mem : f g ∈ (Subgroup.derivedSeries G n).map f := ⟨g,hg,rfl⟩
    rw [Subgroup.map_derivedSeries_eq surj,hn] at mem
    exact mem

variable {M : Type*} [AddCommGroup M] [DistribMulAction G M]

theorem nextLayer {p n k : ℕ}
    (first : ∀ g ∈ Subgroup.derivedSeries G k, ∀ x : M, p • x = 0 → g • x = x)
    (lower : ∀ g ∈ Subgroup.derivedSeries G k, ∀ x : M, p^n • x = 0 → g • x = x)
    (x : M) (hx : p^(n+1) • x = 0) :
    Subgroup.derivedSeries G (k+1) ≤ MulAction.stabilizer G x := by
  apply Subgroup.commutator_le.mpr
  intro a ha b hb
  let y := (a⁻¹*b⁻¹) • x
  have hy : p^n • (p • y) = 0 := by
    rw [← mul_smul,← pow_succ]
    unfold y
    rw [smul_comm,hx,smul_zero]
  have diff (g : G) (hg : g ∈ Subgroup.derivedSeries G k) : p • (g • y - y) = 0 := by
    rw [smul_sub,smul_comm p g,lower g hg _ hy,sub_self]
  have h₁ := first a ha _ (diff b hb)
  have h₂ := first b hb _ (diff a ha)
  rw [smul_sub] at h₁ h₂
  have eq : a • (b • y) = b • (a • y) := by
    rw [← sub_add_cancel (a • b • y) (a • y),h₁,
      ← sub_add_cancel (b • a • y) (b • y),h₂]
    abel
  change (a*b*a⁻¹*b⁻¹) • x = x
  rw [mul_assoc (a*b),mul_smul,mul_smul]
  change a • b • y = x
  rw [eq]
  unfold y
  rw [mul_smul,smul_inv_smul,smul_inv_smul]

theorem coreKillsPrimary (p : ℕ) (f : G →* B) (surj : Function.Surjective f)
    (op : IsOpen (f.ker : Set G))
    (ker : ∀ g, g ∈ f.ker ↔ ∀ x : M, p • x = 0 → g • x = x)
    (closed : ∀ x : M, IsClosed (MulAction.stabilizer G x : Set G)) :
    (∀ g ∈ residualCore G, ∀ n : ℕ, ∀ x : M, p^n • x = 0 → g • x = x) ↔
      Group.IsSolvable B := by
  constructor
  · intro fixes
    apply (coreKillsQuotient f surj op).mp
    exact fun g hg => (ker g).mpr fun x hx => fixes g hg 1 x (by simpa using hx)
  · rintro ⟨k,hk⟩
    have base : Subgroup.derivedSeries G k ≤ f.ker := by
      intro g hg
      have mem : f g ∈ (Subgroup.derivedSeries G k).map f := ⟨g,hg,rfl⟩
      rw [Subgroup.map_derivedSeries_eq surj,hk] at mem
      exact mem
    have layers (n : ℕ) : ∀ x : M, p^n • x = 0 →
        Subgroup.derivedSeries G (k+n) ≤ MulAction.stabilizer G x := by
      induction n with
      | zero =>
        intro x hx g _
        have hz : x = 0 := by simpa using hx
        rw [hz]
        exact smul_zero g
      | succ n ih =>
        intro x hx
        rw [← Nat.add_assoc]
        exact nextLayer (fun g hg => (ker g).mp
          (base (Subgroup.derivedSeries_antitone G (Nat.le_add_right k n) hg)))
          (fun g hg y hy => ih y hy hg) x hx
    intro g hg n x hx
    exact Subgroup.topologicalClosure_minimal _ (layers n x hx) (closed x)
      (Subgroup.mem_iInf.mp hg (k+n))

end Q473Plus.Exact
