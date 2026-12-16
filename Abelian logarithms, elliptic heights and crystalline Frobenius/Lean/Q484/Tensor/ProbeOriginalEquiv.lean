import Q484.Tensor.ProbeOriginalPorts
import Q484.Spectral.LatticeCellFamily

namespace Q484.Tensor
open Q484.Spectral
noncomputable section
open scoped Classical

variable {S J : Type} [Fintype S] {r : ℕ} (R : ℕ) (e : S ↪ Fin r)
    (support : J → Set S) (A : J → Type) [∀ j, Fintype (A j)]
    (ha : ∀ j, 0 < Fintype.card (A j))
    (D : S → Type) (read : ∀ i, D i ≃ (∀ j, i ∈ support j → A j))

def originalLetter (j : J) : A j ≃ ZMod (Fintype.card (A j)) := by
  letI : NeZero (Fintype.card (A j)) := ⟨(ha j).ne'⟩
  exact Fintype.equivOfCardEq (ZMod.card _).symm

private def originalEncode (x : ∀ i, D i) (s : Fin r) :
    latticeSiteAlphabet (originalPorts R e support A ha) s := fun j =>
  let h := (originalPorts_site R e support A ha j.val s).mp j.property
  originalLetter A ha j.val (read h.choose (x h.choose) j.val h.choose_spec.1)

private theorem originalEncode_apply (x : ∀ i, D i) (i : S) (j : J) (h : i ∈ support j) :
    originalEncode R e support A ha D read x (e i)
      ⟨j,(originalPorts_mem R e support A ha j i).mpr h⟩ =
      originalLetter A ha j (read i (x i) j h) := by
  let t := (originalPorts_site R e support A ha j (e i)).mp
    ((originalPorts_mem R e support A ha j i).mpr h)
  have aux (k : S) (hk : k ∈ support j) (he : e k = e i) :
      originalLetter A ha j (read k (x k) j hk) =
      originalLetter A ha j (read i (x i) j h) := by
    obtain rfl := e.injective he
    rfl
  exact aux t.choose t.choose_spec.1 t.choose_spec.2

def originalEquiv : (∀ i, D i) ≃ (∀ s, latticeSiteAlphabet (originalPorts R e support A ha) s) where
  toFun := originalEncode R e support A ha D read
  invFun z i := (read i).symm fun j h =>
    (originalLetter A ha j).symm (z (e i) ⟨j,(originalPorts_mem R e support A ha j i).mpr h⟩)
  left_inv x := by
    funext i
    apply (read i).injective
    rw [Equiv.apply_symm_apply]
    funext j h
    rw [originalEncode_apply R e support A ha D read x i j h, Equiv.symm_apply_apply]
  right_inv z := by
    funext s j
    rcases j with ⟨j,hj⟩
    obtain ⟨i,h,rfl⟩ := (originalPorts_site R e support A ha j s).mp hj
    rw [originalEncode_apply R e support A ha D read _ i j h, Equiv.apply_symm_apply]
    exact (originalLetter A ha j).apply_symm_apply (z (e i) ⟨j,hj⟩)

theorem originalEquiv_apply (x : ∀ i, D i) (i : S) (j : J) (h : i ∈ support j) :
    originalEquiv R e support A ha D read x (e i)
      ⟨j,(originalPorts_mem R e support A ha j i).mpr h⟩ =
      originalLetter A ha j (read i (x i) j h) :=
  originalEncode_apply R e support A ha D read x i j h

theorem originalEquiv_symm_apply (z : ∀ s, latticeSiteAlphabet (originalPorts R e support A ha) s)
    (i : S) (j : J) (h : i ∈ support j) :
    read i ((originalEquiv R e support A ha D read).symm z i) j h =
      (originalLetter A ha j).symm (z (e i) ⟨j,(originalPorts_mem R e support A ha j i).mpr h⟩) := by
  exact congrFun (congrFun ((read i).apply_symm_apply (fun a ha_mem =>
    (originalLetter A ha a).symm (z (e i) ⟨a,(originalPorts_mem R e support A ha a i).mpr ha_mem⟩))) j) h

end
end Q484.Tensor


