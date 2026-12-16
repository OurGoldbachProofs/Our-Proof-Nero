import Q484.Spectral.LatticeCellFamily

namespace Q484.Tensor
open Q484.Spectral
noncomputable section
open scoped Classical

variable {r R : ℕ} {J A : Type} (P : J → FixedPorts r R) (U : A → FixedPorts r R)

private def joinProbe (s : Fin r) (x : latticeSiteAlphabet P s × latticeSiteAlphabet U s) :
    latticeSiteAlphabet (Sum.elim P U) s
  | ⟨.inl j, hj⟩ => x.1 ⟨j, hj⟩
  | ⟨.inr a, ha⟩ => x.2 ⟨a, ha⟩

def probeAlphabet (s : Fin r) :
    latticeSiteAlphabet (Sum.elim P U) s ≃ latticeSiteAlphabet P s × latticeSiteAlphabet U s where
  toFun z := (fun j => z ⟨.inl j.val, j.property⟩, fun a => z ⟨.inr a.val, a.property⟩)
  invFun := joinProbe P U s
  left_inv z := by
    funext i
    rcases i with ⟨j | a, hi⟩ <;> rfl
  right_inv x := by
    apply Prod.ext <;> funext i <;> rfl

variable {P U} {g : Fin r → ℝ} (c : PortChoice (Sum.elim P U) g)

def siteToCell {K : Type} (F : (∀ s, latticeSiteAlphabet (Sum.elim P U) s) → K) :
    CellArray c K :=
  Matrix.of fun x y => F ((latticeCellEquiv c).symm (x,y))

theorem siteToCell_entry (F : (∀ s, latticeSiteAlphabet (Sum.elim P U) s) → ℝ)
    (z : ∀ s, latticeSiteAlphabet (Sum.elim P U) s) :
    latticeCellArray c (siteToCell c F) z = (F z : ℂ) := by
  change (F ((latticeCellEquiv c).symm (latticeCellEquiv c z)) : ℂ) = _
  rw [Equiv.symm_apply_apply]

def probeCell (V : (∀ s, latticeSiteAlphabet P s) → ℝ)
    (W : (∀ s, latticeSiteAlphabet U s) → ℝ) : CellArray c ℝ :=
  siteToCell c fun z =>
    V (fun s => (probeAlphabet P U s (z s)).1) * W (fun s => (probeAlphabet P U s (z s)).2)

theorem probeCell_entry (V : (∀ s, latticeSiteAlphabet P s) → ℝ)
    (W : (∀ s, latticeSiteAlphabet U s) → ℝ)
    (z : ∀ s, latticeSiteAlphabet (Sum.elim P U) s) :
    latticeCellArray c (probeCell c V W) z =
      (V (fun s => (probeAlphabet P U s (z s)).1) : ℂ) *
      (W (fun s => (probeAlphabet P U s (z s)).2) : ℂ) := by
  rw [probeCell, siteToCell_entry, Complex.ofReal_mul]

theorem probeCell_complex (V : (∀ s, latticeSiteAlphabet P s) → ℂ)
    (W : (∀ s, latticeSiteAlphabet U s) → ℂ)
    (h : ∀ x y, (V x * W y).im = 0) :
    ∃ T : CellArray c ℝ, ∀ z, latticeCellArray c T z =
      V (fun s => (probeAlphabet P U s (z s)).1) *
      W (fun s => (probeAlphabet P U s (z s)).2) := by
  refine ⟨siteToCell c (fun z =>
    (V (fun s => (probeAlphabet P U s (z s)).1) *
     W (fun s => (probeAlphabet P U s (z s)).2)).re), ?_⟩
  intro z
  rw [siteToCell_entry]
  apply Complex.ext
  · rfl
  · exact (h _ _).symm

end
end Q484.Tensor
