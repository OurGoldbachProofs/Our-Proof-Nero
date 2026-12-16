import Q484.TraceFull.RawModel
import Q484.Spectral.ReindexGauge

namespace Q484.ExtensionsFull
open Q484.General Q484.Compression Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth
open Q484.TraceFull Matrix
variable {Core Rep : Type} [Fintype Core] [DecidableEq Core] [Fintype Rep] [DecidableEq Rep]
  {H m N s copies digits width : ℕ} {entryBound budget tolerance cap : ℝ}
  {sample : Matrix (sliceWords m s × sliceEndpoint H m N s) (sliceEndpoint H m N s) ℂ}

private theorem letter_fin {C R : Type} [DecidableEq R] (c : C ≃ Core) (r : R ≃ Rep)
    (B : Fin copies → Matrix Core Core ℂ)
    (D : Matrix (Fin copies × (Rep × Core)) (Fin copies × (Rep × Core)) ℂ) :
    let e := (Equiv.refl (Fin copies)).prodCongr (r.prodCongr c)
    (assignedBlocks (repeatedInput Rep B) + D).submatrix e e =
      assignedBlocks (repeatedInput R (fun k => (B k).submatrix c c)) + D.submatrix e e := by
  intro e
  ext x y
  simp [e, assignedBlocks, repeatedInput, Matrix.one_apply, r.injective.eq_iff]

theorem registerModel_fin
    (h : RegisterModel Core Rep H m N s copies digits width entryBound budget tolerance sample) :
    RegisterModel (Fin (Fintype.card Core)) (Fin (Fintype.card Rep)) H m N s
      copies digits width entryBound budget tolerance sample := by
  obtain ⟨B,D,R,L,M,hB,hD,hd,hR,hL,ht,hm⟩ := h
  let c := (Fintype.equivFin Core).symm
  let r := (Fintype.equivFin Rep).symm
  let e := (Equiv.refl (Fin copies)).prodCongr (r.prodCongr c)
  refine ⟨fun i b k => (B i b k).submatrix c c, fun i b => (D i b).submatrix e e,
    R.submatrix e id, L.submatrix id e, M, fun i b k x y => hB i b k (c x) (c y),
    fun i b => (gaugeRank_reindex e (D i b)).le.trans (hD i b),
    fun i b x y => hd i b (e x) (e y), fun x y => hR (e x) y,
    fun x y => hL x (e y), ht, ?_⟩
  intro j
  have hj := hm j
  rw [gaugeEndpoints_reindex e] at hj
  simp only [e, letter_fin] at hj
  exact hj

theorem registerModel_raw_fin (hentry : entryBound ≤ cap + 2 / (2 : ℝ)^digits)
    (hbudget : budget ≤ cap)
    (h : RegisterModel Core Rep H m N s copies digits width entryBound budget tolerance sample) :
    RawModel (Fin (Fintype.card Core)) (Fin (Fintype.card Rep)) H m N s
      copies width cap tolerance sample := by
  obtain ⟨B,D,R,L,M,hB,hD,hd,hR,hL,ht,hm⟩ := registerModel_fin h
  have bound {z : ℂ} (hz : EntryRange digits entryBound z) : ‖z‖ ≤ cap :=
    le_of_add_le_add_right (hz.1.trans hentry)
  exact ⟨B,D,R,L,M,fun i b k x y => bound (hB i b k x y),hD,
    fun i b x y => (hd i b x y).trans hbudget,fun x y => bound (hR x y),
    fun x y => bound (hL x y),ht,hm⟩

theorem registerModel_raw_budget
    (h : RegisterModel Core Rep H m N s copies digits width
      (budget + 2 / (2 : ℝ)^digits) budget tolerance sample) :
    RawModel (Fin (Fintype.card Core)) (Fin (Fintype.card Rep)) H m N s
      copies width budget tolerance sample :=
  registerModel_raw_fin le_rfl le_rfl h

end Q484.ExtensionsFull
