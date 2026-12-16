import Q484.Tensor.ProbeOriginalMatrix
import Q484.Tensor.ProbeOriginalError
import Q484.Tensor.ProbePortData

namespace Q484.Tensor
open Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {S J : Type} {r : ℕ}

def originalIndicator [Fintype S] [Fintype J] (support : J → Set S)
    (A : J → Type) [∀ j, Fintype (A j)] (D : S → Type)
    (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j)) (z : ∀ i, D i) : ℝ :=
  if ∃ a : ∀ j, A j, ∀ i j (h : i ∈ support j), read i (z i) j h = a j then 1 else 0

def probeOriginalData [Fintype S] [Fintype J] (e : S ↪ Fin r)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j)) (hs : ∀ j, (support j).Nonempty)
    (D : S → Type) [∀ i, Fintype (D i)]
    (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))
    (p : S → ℝ × ℝ) (x : Fin r → ℝ × ℝ) (g : Fin r → ℝ) (hg : Function.Injective g)
    (Z G : (∀ i, D i) → ℝ) (b q : ℕ)
    (hZ : ∀ z, ∃ a : ℤ, Z z = (a : ℝ) / 2 ^ b)
    (hG : ∀ z, ∃ a : ℤ, G z = 2 ^ q * (a : ℝ))
    (ok : ProbeImage → Prop)
    (natural : ∀ R (f : ProbeImage), ok f → ∀ V : (∀ i, D i) → ℝ, V ≠ 0 →
      f.cost (Fin r) x (latticeSiteAlphabet (originalPorts R e support A ha))
        (fun z => (V ((originalEquiv R e support A ha D read).symm z) : ℂ)) ≤
      f.cost S p D (fun i => (V i : ℂ))) :
    ProbePortData (fun R => originalPorts R e support A ha) x (Set.range e) b q
      (frob (originalIndicator support A D read - Z - G) / frob (originalIndicator support A D read))
      ok (fun f => f.cost S p D (fun i => (Z i : ℂ)))
      (fun f => f.cost S p D (fun i => ((originalIndicator support A D read - Z - G) i : ℂ)))
      (fun f => f.cost S p D (fun i => (G i : ℂ))) := by
  let c := fun R => originalPortChoice R e support A ha hs g hg
  let a := fun R => originalMatrixEquiv R e support A ha D read (c R)
  let Y := originalIndicator support A D read
  have hY (R : ℕ) (z : ∀ i, D i) :
      latticeCellMatrix (c R) (a R z).1 (a R z).2 = (Y z : ℂ) := by
    unfold a Y originalIndicator
    rw [originalMatrix]
  refine {
    g := g
    injective := hg
    c := c
    E := fun R => probeOriginal (c R) (a R) (Y - Z - G)
    Z := fun R => probeOriginal (c R) (a R) Z
    G := fun R => probeOriginal (c R) (a R) G
    split := fun R => probeOriginal_split (c R) (a R) Y Z G (hY R)
    error := fun R => probeOriginal_error (c R) (a R) Y Z G (hY R)
    den := fun R => probeOriginal_den (c R) (a R) Z b hZ
    divisible := fun R => probeOriginal_divisible (c R) (a R) G q hG
    sites := fun R j _ h => originalPorts_range R e support A ha j h
    read := ?_ }
  intro R f hf
  have hread (V : (∀ i, D i) → ℝ) (hV : probeOriginal (c R) (a R) V ≠ 0) :
      f.cost (Fin r) x (latticeSiteAlphabet (originalPorts R e support A ha))
        (latticeCellArray (c R) (probeOriginal (c R) (a R) V)) ≤
      f.cost S p D (fun i => (V i : ℂ)) := by
    have hn : V ≠ 0 := by
      intro hv
      apply hV
      subst V
      rfl
    have he : latticeCellArray (c R) (probeOriginal (c R) (a R) V) =
        fun z => (V ((originalEquiv R e support A ha D read).symm z) : ℂ) := by
      funext z
      change (V ((originalEquiv R e support A ha D read).symm
        ((latticeCellEquiv (c R)).symm (latticeCellEquiv (c R) z))) : ℂ) = _
      rw [Equiv.symm_apply_apply]
    rw [he]
    exact natural R f hf V hn
  exact ⟨hread (Y - Z - G), hread Z, hread G⟩

end
end Q484.Tensor
