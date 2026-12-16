import Q484.Readout.JetPeriod

namespace Q484.Readout
noncomputable section

variable {G K I : Type*} [Group G] [Field K]
  (f : G → (I → K) →ₗ[K] (I → K)) (t : G → I → K)
  (hf : ∀ g h x, f (g * h) x = f g (f h x))
  (ho : ∀ x, f 1 x = x) (ht : ∀ g h, t (g * h) = t g + f g (t h))

private def affineBlock (g : G) :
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
private theorem affineBlock_one (p : K × (I → K) × (I → I → K)) :
    affineBlock f t 1 p = p := by
  have h := ht 1 1
  rw [one_mul, ho] at h
  have hz : t 1 = 0 := add_left_cancel (show t 1 + t 1 = t 1 + 0 by rw [← h, add_zero])
  rcases p with ⟨x,w,S⟩
  change (x, f 1 w + x • t 1, fun j => f 1 (S j)) = (x,w,S)
  simp only [ho, hz, smul_zero, add_zero]

include hf ht in
private theorem affineBlock_mul (g h : G) (p : K × (I → K) × (I → I → K)) :
    affineBlock f t (g * h) p = affineBlock f t g (affineBlock f t h p) := by
  rcases p with ⟨x,w,S⟩
  change (x, f (g*h) w + x • t (g*h), fun j => f (g*h) (S j)) =
    (x, f g (f h w + x • t h) + x • t g, fun j => f g (f h (S j)))
  simp only [hf, ht, map_add, map_smul, smul_add, add_assoc]
  rw [add_comm (x • t g)]

def affineAction (hf : ∀ g h x, f (g * h) x = f g (f h x))
    (ho : ∀ x, f 1 x = x) (ht : ∀ g h, t (g * h) = t g + f g (t h)) :
    G →* ((Unit ⊕ I ⊕ (I × I) → K) ≃ₗ[K] (Unit ⊕ I ⊕ (I × I) → K)) where
  toFun g :=
    let e : (K × (I → K) × (I → I → K)) ≃ₗ[K] (K × (I → K) × (I → I → K)) :=
      { toLinearMap := affineBlock f t g
        invFun := affineBlock f t g⁻¹
        left_inv := by
          intro p
          change affineBlock f t g⁻¹ (affineBlock f t g p) = p
          rw [← affineBlock_mul f t hf ht, inv_mul_cancel, affineBlock_one f t ho ht]
        right_inv := by
          intro p
          change affineBlock f t g (affineBlock f t g⁻¹ p) = p
          rw [← affineBlock_mul f t hf ht, mul_inv_cancel, affineBlock_one f t ho ht] }
    blockColumns.symm.trans (e.trans blockColumns)
  map_one' := by
    apply LinearEquiv.ext
    intro y
    change blockColumns (affineBlock f t 1 (blockColumns.symm y)) = y
    rw [affineBlock_one f t ho ht, LinearEquiv.apply_symm_apply]
  map_mul' := by
    intro g h
    apply LinearEquiv.ext
    intro y
    change blockColumns (affineBlock f t (g*h) (blockColumns.symm y)) =
      blockColumns (affineBlock f t g (blockColumns.symm
        (blockColumns (affineBlock f t h (blockColumns.symm y)))))
    rw [LinearEquiv.symm_apply_apply, affineBlock_mul f t hf ht]

theorem affineAction_apply (g : G) (x : K) (w : I → K) (S : I → I → K) :
    affineAction f t hf ho ht g (blockColumns (x,w,S)) =
      blockColumns (x, f g w + x • t g, fun j => f g (S j)) := rfl

theorem affineAction_eq_shear (g : G) (u : I → K)
    (h : ∀ w, f g w = w) (hu : t g = u) :
    affineAction f t hf ho ht g = coordinateShear u := by
  apply LinearEquiv.ext
  intro y
  obtain ⟨⟨x,w,S⟩, rfl⟩ := (blockColumns (ι := I) (K := K)).surjective y
  rw [affineAction_apply]
  simp only [h, hu]
  rfl

end
end Q484.Readout
