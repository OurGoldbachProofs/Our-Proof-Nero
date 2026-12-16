import Q484.Readout.JetPeriod

namespace Q484.Readout
noncomputable section

def ringColumns {I K : Type*} [CommRing K] :
    (K × (I → K) × (I → I → K)) ≃ₗ[K] (Unit ⊕ I ⊕ (I × I) → K) where
  toFun p := Sum.elim (fun _ => p.1) (Sum.elim p.2.1 (fun ij => p.2.2 ij.2 ij.1))
  invFun y := (y (.inl ()), fun i => y (.inr (.inl i)),
    fun j i => y (.inr (.inr (i,j))))
  left_inv := by intro p; rfl
  right_inv := by
    intro y
    funext i
    rcases i with (_ | i | ij) <;> rfl
  map_add' := by
    intro p q
    funext i
    rcases i with (_ | i | ij) <;> rfl
  map_smul' := by
    intro a p
    funext i
    rcases i with (_ | i | ij) <;> rfl

variable {G K I : Type*} [Group G] [CommRing K]
  (f : G → (I → K) →ₗ[K] (I → K)) (t : G → I → K)
  (hf : ∀ g h x, f (g * h) x = f g (f h x))
  (ho : ∀ x, f 1 x = x) (ht : ∀ g h, t (g * h) = t g + f g (t h))

private def ringAffineBlock (g : G) :
    Module.End K (K × (I → K) × (I → I → K)) where
  toFun p := (p.1, f g p.2.1 + p.1 • t g, fun j => f g (p.2.2 j))
  map_add' := by
    rintro ⟨x,w,S⟩ ⟨y,v,T⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change f g (w + v) + (x + y) • t g = (f g w + x • t g) + (f g v + y • t g)
      rw [map_add, add_smul, add_add_add_comm]
    · funext j
      exact map_add (f g) (S j) (T j)
  map_smul' := by
    rintro a ⟨x,w,S⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · change f g (a • w) + (a * x) • t g = a • (f g w + x • t g)
      rw [map_smul, mul_smul, smul_add]
    · funext j
      exact map_smul (f g) a (S j)

include ho ht in
private theorem ringAffineBlock_one (p : K × (I → K) × (I → I → K)) :
    ringAffineBlock f t 1 p = p := by
  have h := ht 1 1
  rw [one_mul, ho] at h
  have hz : t 1 = 0 := add_left_cancel (show t 1 + t 1 = t 1 + 0 by rw [← h, add_zero])
  rcases p with ⟨x,w,S⟩
  change (x, f 1 w + x • t 1, fun j => f 1 (S j)) = (x,w,S)
  simp only [ho, hz, smul_zero, add_zero]

include hf ht in
private theorem ringAffineBlock_mul (g h : G) (p : K × (I → K) × (I → I → K)) :
    ringAffineBlock f t (g * h) p = ringAffineBlock f t g (ringAffineBlock f t h p) := by
  rcases p with ⟨x,w,S⟩
  change (x, f (g*h) w + x • t (g*h), fun j => f (g*h) (S j)) =
    (x, f g (f h w + x • t h) + x • t g, fun j => f g (f h (S j)))
  simp only [hf, ht, map_add, map_smul, smul_add, add_assoc]
  rw [add_comm (x • t g)]

def ringAffineAction (hf : ∀ g h x, f (g * h) x = f g (f h x))
    (ho : ∀ x, f 1 x = x) (ht : ∀ g h, t (g * h) = t g + f g (t h)) :
    G →* ((Unit ⊕ I ⊕ (I × I) → K) ≃ₗ[K] (Unit ⊕ I ⊕ (I × I) → K)) where
  toFun g :=
    let e : (K × (I → K) × (I → I → K)) ≃ₗ[K] (K × (I → K) × (I → I → K)) :=
      { toLinearMap := ringAffineBlock f t g
        invFun := ringAffineBlock f t g⁻¹
        left_inv := by
          intro p
          change ringAffineBlock f t g⁻¹ (ringAffineBlock f t g p) = p
          rw [← ringAffineBlock_mul f t hf ht, inv_mul_cancel, ringAffineBlock_one f t ho ht]
        right_inv := by
          intro p
          change ringAffineBlock f t g (ringAffineBlock f t g⁻¹ p) = p
          rw [← ringAffineBlock_mul f t hf ht, mul_inv_cancel, ringAffineBlock_one f t ho ht] }
    ringColumns.symm.trans (e.trans ringColumns)
  map_one' := by
    apply LinearEquiv.ext
    intro y
    change ringColumns (ringAffineBlock f t 1 (ringColumns.symm y)) = y
    rw [ringAffineBlock_one f t ho ht, LinearEquiv.apply_symm_apply]
  map_mul' := by
    intro g h
    apply LinearEquiv.ext
    intro y
    change ringColumns (ringAffineBlock f t (g*h) (ringColumns.symm y)) =
      ringColumns (ringAffineBlock f t g (ringColumns.symm
        (ringColumns (ringAffineBlock f t h (ringColumns.symm y)))))
    rw [LinearEquiv.symm_apply_apply, ringAffineBlock_mul f t hf ht]

theorem ringAffineAction_apply (g : G) (x : K) (w : I → K) (S : I → I → K) :
    ringAffineAction f t hf ho ht g (ringColumns (x,w,S)) =
      ringColumns (x, f g w + x • t g, fun j => f g (S j)) := rfl


end
end Q484.Readout
