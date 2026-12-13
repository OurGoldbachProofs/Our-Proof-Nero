import HistoryEmbedding
import MarkerAPI

namespace E949.History.Embedding
open E949.Ranked E949.Restriction.Padding
open scoped Classical
noncomputable section
variable {α : Type} [LinearOrder α] [OrderBot α] {I X : Frame α} {src : X.coord → I.coord}

theorem transfer_pair (e : Embedding I X src) {a i k : I.coord}
    (h : I.ht a ≤ rank I.ht I.pair {i,k}) :
    X.ht (e.f a) ≤ rank X.ht X.pair {e.f i,e.f k} := by
  have compare := e.branch.comparison a (Set.mem_univ _) {i,k} (fun _ _ => Set.mem_univ _)
  simp only [Finset.image_insert,Finset.image_singleton] at compare
  exact le_of_not_gt fun hn => h.not_gt (compare.mpr hn)

theorem transfer_closure (e : Embedding I X src) {a i k : I.coord}
    (ne : i ≠ k) (h : a ∈ I.closure i k) :
    e.f a ∈ X.closure (e.f i) (e.f k) :=
  (e.branch.closure i (Set.mem_univ _) k (Set.mem_univ _) ne a (Set.mem_univ _)).mp h

theorem supported_index (e : Embedding I X src) {t : I.coord → ℚ}
    {a : X.coord} (ha : e.send t a ≠ 0) : e.f (src a) = a := by
  have mem : a ∈ Set.range e.f := by
    by_contra n
    exact ha (e.labels.2 t a n)
  obtain ⟨i,rfl⟩ := mem
  rw [e.origin]

theorem supported_value (e : Embedding I X src) {t : I.coord → ℚ}
    {a : X.coord} (ha : e.send t a ≠ 0) : e.send t a = t (src a) := by
  exact (congrArg (e.send t) (e.supported_index ha)).symm.trans (e.labels.1 t _)

theorem unsplit_send (e : Embedding I X src) (side : I.coord → Option Bool)
    (t : I.coord → ℚ) : Unsplit X src side (e.send t) := by
  rintro i k ⟨ne,same,_,wi,wk⟩
  exact ne ((e.supported_index wi).symm.trans
    ((congrArg e.f same).trans (e.supported_index wk)))

theorem send_height_le (e : Embedding I X src) {t : I.coord → ℚ} {d : α}
    (bound : ∀ i, t i ≠ 0 → X.ht (e.f i) ≤ d) :
    height X.ht (e.send t) ≤ d := by
  apply Finset.sup_le
  intro i hi
  have ne := mem_nz.mp hi
  have atI : t (src i) ≠ 0 := by rwa [← e.supported_value ne]
  exact (congrArg X.ht (e.supported_index ne)).symm.le.trans (bound _ atI)

theorem send_top (e : Embedding I X src) {t : I.coord → ℚ} {a : I.coord}
    (bound : ∀ i, t i ≠ 0 → I.ht i ≤ I.ht a) :
    height X.ht (e.send t) ≤ X.ht (e.f a) :=
  e.send_height_le fun i hi =>
    (e.branch.order i (Set.mem_univ _) a (Set.mem_univ _)).mp (bound i hi)

#print axioms transfer_pair
#print axioms transfer_closure
#print axioms send_top
end
end E949.History.Embedding

