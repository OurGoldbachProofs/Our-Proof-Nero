import Q484.Signed.CMMarkCommon
import Q484.HeightGrid.MarkReindex

namespace Q484.Signed
open Q484.HeightGrid

variable {I T F V X Y : Type} [Field F] [NumberField F]
    {K : V → Type} [∀ v, NormedField (K v)]
    {c : I → F} {φ : ∀ v, MvPolynomial (MarkParam I T) F →+* K v}
    {base N factor cut d p : ℕ} {A : V → ℝ}

theorem CMCommonExpansion.of_entries (M : ∀ v, Matrix X Y (K v))
    (h : ∀ i j, CMCommonExpansion c φ base N factor cut d p A
      (fun v => Matrix.of fun _ _ : Unit => M v i j)) :
    CMCommonExpansion c φ base N factor cut d p A M := by
  choose Z W hs hn hd hi using h
  let U := fun a : X × Y => Z a.1 a.2
  let P := fun a : X × Y => W a.1 a.2 () ()
  refine ⟨Σ a, U a, fun i j => MarkSeries.tagged (T := U) P (i,j), ?_, ?_, ?_, ?_⟩
  · intro v i j
    simp only [MarkSeries.tagged_layer]
    exact hs i j v () ()
  · intro v i j m
    rw [MarkSeries.tagged_layer]
    exact hn i j v () () m
  · intro i j m hm
    exact MarkSeries.tagged_degree (T := U) P (i,j) (hd i j () () m hm)
  · intro i j
    exact MarkSeries.tagged_integral (T := U) P (i,j) (hi i j () ())

theorem CMCommonExpansion.entry {M : ∀ v, Matrix X Y (K v)}
    (h : CMCommonExpansion c φ base N factor cut d p A M) (i : X) (j : Y) :
    CMCommonExpansion c φ base N factor cut d p A
      (fun v => Matrix.of fun _ _ : Unit => M v i j) := by
  obtain ⟨Z,W,hs,hn,hd,hi⟩ := h
  exact ⟨Z, fun _ _ => W i j, fun v _ _ => hs v i j, fun v _ _ => hn v i j,
    fun _ _ => hd i j, fun _ _ => hi i j⟩

end Q484.Signed
