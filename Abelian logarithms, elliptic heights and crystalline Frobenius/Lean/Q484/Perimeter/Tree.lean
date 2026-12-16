import Q484.Perimeter.Binary
import Q484.Tensor.ProbeNetworkLaw
import Q484.Tensor.ProbeSelectorRange

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor Real
open scoped Classical
noncomputable section

/-- A rooted tree, recording the vertices already reached and total edge length. -/
inductive TreeSpan {S : Type} (p : S → ℝ × ℝ) : Set S → ℝ → Prop
  | root (i : S) : TreeSpan p {i} 0
  | step {V : Set S} {L : ℝ} {a b : S} (prev : TreeSpan p V L)
      (ha : a ∈ V) (hb : b ∉ V) :
      TreeSpan p (insert b V) (L + cartesianLength (p a) (p b))

variable {S : Type} [Fintype S]

private abbrev treeFin (I : Set S) : ∀ i : S, Fintype (i ∈ I → ZMod 2) :=
  fun i => inferInstanceAs (Fintype (i ∈ I → ZMod 2))

private def treeValue (Q : OrdinarySystem S) (I : Set S) :=
  Q.value (fun i => i ∈ I → ZMod 2) (fullDiagonal I (ZMod 2))

private theorem treeValue_single (Q : OrdinarySystem S) (a : S) :
    treeValue Q {a} ≤ 1 := by
  have he : fullDiagonal ({a} : Set S) (ZMod 2) = fun _ => (1 : ℂ) := by
    funext x
    refine ite_eq_left ⟨x a (by simp), ?_⟩
    intro i hi
    obtain rfl := Set.mem_singleton_iff.mp hi
    rfl
  unfold treeValue
  rw [he]
  have h := Q.pullback_le (D := fun i => i ∈ ({a} : Set S) → ZMod 2)
    (E := fun _ => Unit) (fun _ _ => ()) (fun _ => (1 : ℂ))
  rw [Q.unit 1 one_ne_zero] at h
  exact h

/-- The shared vertex forces the two diagonal labels to be identical. -/
private theorem treeValue_union (Q : OrdinarySystem S) (I J : Set S)
    (h : (I ∩ J).Nonempty) :
    treeValue Q (I ∪ J) ≤ treeValue Q I * treeValue Q J := by
  obtain ⟨a, ha, hb⟩ := h
  let A := fun i => i ∈ I → ZMod 2
  let B := fun i => i ∈ J → ZMod 2
  let C := fun i => i ∈ I ∪ J → ZMod 2
  let f : ∀ i, C i → A i × B i := fun _ x =>
    (fun hi => x (Or.inl hi), fun hj => x (Or.inr hj))
  let T := fun y : ∀ i, A i × B i =>
    fullDiagonal I (ZMod 2) (fun i => (y i).1) *
    fullDiagonal J (ZMod 2) (fun i => (y i).2)
  have he : fullDiagonal (I ∪ J) (ZMod 2) = fun x => T (fun i => f i (x i)) := by
    funext x
    unfold T f fullDiagonal
    by_cases hu : ∃ z : ZMod 2, ∀ i (hi : i ∈ I ∪ J), x i hi = z
    · rw [ite_eq_left hu]
      obtain ⟨z, hz⟩ := hu
      rw [ite_eq_left ⟨z, fun i hi => hz i (Or.inl hi)⟩,
        ite_eq_left ⟨z, fun i hi => hz i (Or.inr hi)⟩, one_mul]
    rw [ite_eq_right hu]
    by_cases hl : ∃ z : ZMod 2, ∀ i (hi : i ∈ I), x i (Or.inl hi) = z
    · rw [ite_eq_left hl, one_mul]
      symm
      apply ite_eq_right
      rintro ⟨w, hw⟩
      obtain ⟨z, hz⟩ := hl
      have hzw := (hz a ha).symm.trans (hw a hb)
      apply hu
      refine ⟨w, fun i hi => ?_⟩
      rcases hi with hi | hi
      · exact (hz i hi).trans hzw
      · exact hw i hi
    · rw [ite_eq_right hl, zero_mul]
  unfold treeValue
  rw [he, ← binary_value Q A B (fullDiagonal I (ZMod 2)) (fullDiagonal J (ZMod 2))]
  exact @OrdinarySystem.pullback_le S _ C (fun i => A i × B i)
    (treeFin (I ∪ J)) (fun i => inferInstanceAs (Fintype (A i × B i))) Q f T

variable {ok : ProbeImage → Prop}

private theorem treeCost_eq {Q : OrdinarySystem S} {t : ℝ} {f : ProbeImage}
    {p : S → ℝ × ℝ} (hn : ProbeNormal f.cost p Q t)
    (I : Set S) (d : ∀ i : S, Fintype (i ∈ I → ZMod 2)) :
    t * (log (treeValue Q I) / log 2) =
      @f.cost S _ p (fun i => i ∈ I → ZMod 2) d (fullDiagonal I (ZMod 2)) := by
  have hd : d = treeFin I := Subsingleton.elim _ _
  rw [hd]
  exact (@hn.value (fun i => i ∈ I → ZMod 2) (treeFin I)
    (fullDiagonal I (ZMod 2)) (fullDiagonal_ne_zero I (ZMod 2))).symm

private theorem tree_bound {r : ℕ} (net : ProbeNetworkLaw ok) (f : ProbeImage)
    (hf : ok f) (p : Fin r → ℝ × ℝ) {Q : OrdinarySystem (Fin r)} {t : ℝ}
    (hn : ProbeNormal f.cost p Q t) {V : Set (Fin r)} {L : ℝ} (h : TreeSpan p V L) :
    t * (log (treeValue Q V) / log 2) ≤ L := by
  have hp (I) : 0 < treeValue Q I := fullDiagonal_positive Q I (ZMod 2)
  have hlog : 0 < log 2 := log_pos (by norm_num)
  induction h with
  | root i =>
    exact mul_nonpos_of_nonneg_of_nonpos hn.nonneg
      (div_nonpos_of_nonpos_of_nonneg (log_nonpos (hp _).le (treeValue_single Q i)) hlog.le)
  | @step V L a b _ ha hb ih =>
    have hab : a ≠ b := fun h => hb (h ▸ ha)
    let J : Set (Fin r) := (↑({a,b} : Finset (Fin r)) : Set (Fin r))
    have hU : insert b V = V ∪ J := by
      ext i
      simp only [J, Set.mem_insert_iff, Set.mem_union, Finset.mem_coe,
        Finset.mem_insert, Finset.mem_singleton]
      by_cases he : i = a
      · subst i
        simp [ha]
      · simp [he, or_comm]
    have hv := treeValue_union Q V J ⟨a,ha,by simp [J]⟩
    have hw : t * (log (treeValue Q J) / log 2) ≤ cartesianLength (p a) (p b) := by
      exact (treeCost_eq hn J (fun i => inferInstanceAs
        (Fintype (i ∈ ({a,b} : Finset (Fin r)) → ZMod 2)))).le.trans
        ((net.wire f hf p a b hab).le.trans (f.short _ _))
    rw [hU]
    have hl := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (log_le_log (hp _) hv) hlog.le) hn.nonneg
    rw [log_mul (hp V).ne' (hp J).ne', add_div, mul_add] at hl
    exact hl.trans (add_le_add ih hw)

theorem uniform_tree {r : ℕ} [Nontrivial (Fin r)] (net : ProbeNetworkLaw ok)
    (f : ProbeImage) (hf : ok f) (p : Fin r → ℝ × ℝ) {L : ℝ}
    (h : TreeSpan p Set.univ L) :
    f.cost (Fin r) p (fun i => i ∈ (Set.univ : Set (Fin r)) → ZMod 2)
      (fullDiagonal Set.univ (ZMod 2)) ≤ L := by
  obtain ⟨Q,t,hn⟩ := net.normal f hf (Fin r) p
  exact (treeCost_eq hn Set.univ (fun i => inferInstanceAs
    (Fintype (i ∈ (Set.univ : Set (Fin r)) → ZMod 2)))).symm.le.trans
    (tree_bound net f hf p hn h)

end
end Q484.Perimeter
