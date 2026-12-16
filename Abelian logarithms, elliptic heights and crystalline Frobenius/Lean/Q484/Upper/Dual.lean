import Q484.Stopping.ResidueMap
import Q484.Tensor.Relabel

namespace Q484.Upper
open Q484.Stopping
noncomputable section

variable {κ : Type} [Fintype κ] [DecidableEq κ] {N p : ℕ}

/-- Coordinate reduction commutes with an arbitrary finite matrix action. -/
theorem residue_mulVec (h : p ∣ N) (A : Matrix κ κ (ZMod N)) (x : κ → ZMod N) :
    residueMap κ h (A.mulVec x) =
      (A.map (ZMod.castHom h (ZMod p))).mulVec (residueMap κ h x) := by
  funext i
  change (ZMod.castHom h (ZMod p)) (∑ j, A i j * x j) =
    ∑ j, (ZMod.castHom h (ZMod p)) (A i j) * (ZMod.castHom h (ZMod p)) (x j)
  rw [map_sum]
  exact Finset.sum_congr rfl fun j _ => map_mul _ _ _

abbrev CoordinateAut (κ : Type) (n : ℕ) :=
  (κ → ZMod n) ≃ₗ[ZMod n] (κ → ZMod n)

def reduceAction (h : p ∣ N) (γ : CoordinateAut κ N) :
    (κ → ZMod p) →ₗ[ZMod p] (κ → ZMod p) :=
  ((LinearMap.toMatrix' γ.toLinearMap).map (ZMod.castHom h (ZMod p))).mulVecLin

theorem reduceAction_apply (h : p ∣ N) (γ : CoordinateAut κ N) (x : κ → ZMod N) :
    reduceAction h γ (residueMap κ h x) = residueMap κ h (γ x) := by
  change ((LinearMap.toMatrix' γ.toLinearMap).map (ZMod.castHom h (ZMod p))).mulVec
    (residueMap κ h x) = _
  rw [← residue_mulVec, LinearMap.toMatrix'_mulVec] <;> rfl

def reduceAut (h : p ∣ N) (γ : CoordinateAut κ N) : CoordinateAut κ p where
  toLinearMap := reduceAction h γ
  invFun := reduceAction h γ.symm
  left_inv := by
    intro y
    obtain ⟨x, rfl⟩ := residueMap_surjective κ h y
    change reduceAction h γ.symm (reduceAction h γ (residueMap κ h x)) = _
    rw [reduceAction_apply, reduceAction_apply, γ.symm_apply_apply]
  right_inv := by
    intro y
    obtain ⟨x, rfl⟩ := residueMap_surjective κ h y
    change reduceAction h γ (reduceAction h γ.symm (residueMap κ h x)) = _
    rw [reduceAction_apply, reduceAction_apply, γ.apply_symm_apply]

theorem reduceAut_apply (h : p ∣ N) (γ : CoordinateAut κ N) (x : κ → ZMod N) :
    reduceAut h γ (residueMap κ h x) = residueMap κ h (γ x) :=
  reduceAction_apply h γ x

/-- The local group actions arise from a single global representation. -/
def reduceRepresentation {G : Type} [Group G] (h : p ∣ N)
    (σ : G →* CoordinateAut κ N) : G →* CoordinateAut κ p where
  toFun g := reduceAut h (σ g)
  map_one' := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := residueMap_surjective κ h y
    rw [reduceAut_apply, map_one] <;> rfl
  map_mul' a b := by
    apply LinearEquiv.ext
    intro y
    obtain ⟨x, rfl⟩ := residueMap_surjective κ h y
    change reduceAut h (σ (a * b)) (residueMap κ h x) =
      reduceAut h (σ a) (reduceAut h (σ b) (residueMap κ h x))
    rw [reduceAut_apply, reduceAut_apply, reduceAut_apply, map_mul] <;> rfl

/-- Supplies the compatibility argument of actual_event_index for every pool. -/
theorem representation_residue {G : Type} [Group G] {pool : Finset ℕ}
    (hd : ∀ l : ↥pool, l.val ∣ N) (σ : G →* CoordinateAut κ N) (g : G) :
    ∀ l : ↥pool, ∀ x, residueMap κ (hd l) ((σ g).toAddEquiv x) =
      reduceRepresentation (hd l) σ g (residueMap κ (hd l) x) :=
  fun l x => (reduceAut_apply (hd l) (σ g) x).symm

open Q484.Tensor

theorem tensorRelabel_residue {d : ℕ} (k : ℕ) (h : p ∣ N)
    (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (x : (Fin k → Fin d) → ZMod N) :
    residueMap _ h ((tensorRelabel k g).toAddEquiv x) =
      (tensorMatrix k (g.val.map (ZMod.castHom h (ZMod p)))).mulVec
        (residueMap _ h x) := by
  change residueMap _ h ((tensorMatrix k g.val).mulVec x) = _
  rw [residue_mulVec]
  have hm : (tensorMatrix k g.val).map (ZMod.castHom h (ZMod p)) =
      tensorMatrix k (g.val.map (ZMod.castHom h (ZMod p))) := by
    ext i j
    change (ZMod.castHom h (ZMod p)) (∏ r, g.val (i r) (j r)) =
      ∏ r, (ZMod.castHom h (ZMod p)) (g.val (i r) (j r))
    rw [map_prod]
  rw [hm]

end
end Q484.Upper
