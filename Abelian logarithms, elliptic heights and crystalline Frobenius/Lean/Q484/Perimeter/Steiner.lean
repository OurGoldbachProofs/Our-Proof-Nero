import Q484.Perimeter.TreeSites
import Q484.Spectral.SubsetDiagonal

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor Real
open scoped Classical
noncomputable section

variable {S T : Type} [Fintype S] [Fintype T]

/-- Sum over the deleted sites. A retained vertex determines the only
possible common symbol of a nonzero extension. -/
private theorem steiner_subset (Q : OrdinarySystem T) (I : Set T) (hi : I.Nonempty) :
    Q.value (fun i => i ∈ I → ZMod 2) (fullDiagonal I (ZMod 2)) ≤
      Q.value (fun i => i ∈ (Set.univ : Set T) → ZMod 2)
        (fullDiagonal Set.univ (ZMod 2)) := by
  obtain ⟨k, hk⟩ := hi
  let M : ∀ i : T, Matrix (i ∈ I → ZMod 2)
      (i ∈ (Set.univ : Set T) → ZMod 2) ℂ :=
    fun i y z => if ∀ h : i ∈ I, y h = z (Set.mem_univ i) then 1 else 0
  have he : contractSites M (fullDiagonal Set.univ (ZMod 2)) =
      fullDiagonal I (ZMod 2) := by
    funext y
    unfold contractSites
    rw [Finset.sum_eq_single (fun _ _ => y k hk)]
    · have hc : fullDiagonal (Set.univ : Set T) (ZMod 2) (fun _ _ => y k hk) = 1 :=
        ite_eq_left ⟨y k hk, fun _ _ => rfl⟩
      rw [hc, mul_one]
      by_cases hy : ∃ a : ZMod 2, ∀ i (h : i ∈ I), y i h = a
      · rw [fullDiagonal, ite_eq_left hy]
        obtain ⟨a,ha⟩ := hy
        exact Finset.prod_eq_one fun i _ =>
          ite_eq_left (fun h => (ha i h).trans (ha k hk).symm)
      · rw [fullDiagonal, ite_eq_right hy]
        obtain ⟨i,hn⟩ := not_forall.mp (fun h => hy ⟨y k hk,h⟩ :
          ¬ ∀ i (h : i ∈ I), y i h = y k hk)
        exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hn)
    · intro z _ hz
      by_cases hc : ∃ a : ZMod 2, ∀ i (h : i ∈ (Set.univ : Set T)), z i h = a
      · obtain ⟨a,ha⟩ := hc
        have hn : ¬ ∀ h : k ∈ I, y k h = z k (Set.mem_univ k) := by
          intro heq
          apply hz
          funext i h
          exact (ha i h).trans ((heq hk).trans (ha k (Set.mem_univ k))).symm
        rw [Finset.prod_eq_zero (Finset.mem_univ k) (by unfold M; exact ite_eq_right hn),
          zero_mul]
      · rw [fullDiagonal, ite_eq_right hc, mul_zero]
    · simp
  rw [← he]
  exact Q.mono _ _ M _

private theorem steiner_cost {f : ProbeImage} {x : T → ℝ × ℝ}
    {Q : OrdinarySystem T} {t : ℝ} (hn : ProbeNormal f.cost x Q t)
    (I : Set T) [Fintype ↥I] (hi : I.Nonempty) :
    f.cost ↥I (fun i => x i.val) (fun i => i ∈ (Set.univ : Set ↥I) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤
    f.cost T x (fun i => i ∈ (Set.univ : Set T) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) := by
  rw [hn.placed (fun i : ↥I => i.val) _ _ (fullDiagonal_ne_zero _ _),
    ← subsetDiagonal Q I (ZMod 2), hn.value _ _ (fullDiagonal_ne_zero _ _)]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right (log_le_log (fullDiagonal_positive Q I (ZMod 2))
      (steiner_subset Q I hi)) (log_pos (by norm_num : (1 : ℝ) < 2)).le) hn.nonneg

/-- A spanning tree may use extra vertices. Its length bounds the price
of the binary selector on the original terminals. -/
theorem uniform_steiner {ok : ProbeImage → Prop} [Nontrivial S]
    (net : ProbeNetworkLaw ok) (f : ProbeImage) (hf : ok f)
    (e : S ↪ T) (x : T → ℝ × ℝ) (p : S → ℝ × ℝ) (he : ∀ i, x (e i) = p i)
    {L : ℝ} (h : TreeSpan x Set.univ L) :
    f.cost S p (fun i => i ∈ (Set.univ : Set S) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ L := by
  letI : Nontrivial T := e.injective.nontrivial
  let u := Equiv.ofInjective e e.injective
  letI : Nontrivial ↥(Set.range e) := u.injective.nontrivial
  obtain ⟨Q,t,hn⟩ := net.normal f hf T x
  obtain ⟨R,s,hr⟩ := net.normal f hf ↥(Set.range e) (fun i => x i.val)
  have hrange := probeSelectorEquiv u (fun i => x i.val) hr
  have hp : (fun i => x (u i).val) = p := funext he
  rw [hp] at hrange
  exact hrange.symm.le.trans ((steiner_cost hn (Set.range e) (Set.range_nonempty e)).trans
    (uniform_tree_sites net f hf x h))

end
end Q484.Perimeter
