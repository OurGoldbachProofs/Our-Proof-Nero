import Q473.PrimeBridge.FromLevels

namespace Q473Plus.Surface
open Q473.PrimeBridge Q473.DepthBridge Matrix
variable {p : ℕ} [Fact p.Prime] {X Y Γ Δ : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Group Γ] [Group Δ] [DistribMulAction Γ X] [DistribMulAction Δ Y]

noncomputable def layerTransfer (e : Y ≃+ X) (p n : ℕ) :
    killedBy Y p n ≃+ killedBy X p n where
  toFun x := ⟨e x.val,by
    change (p^n) • e x.val = 0
    rw [← map_nsmul,show (p^n) • x.val = 0 from x.property,map_zero]⟩
  invFun x := ⟨e.symm x.val,by
    change (p^n) • e.symm x.val = 0
    rw [← map_nsmul,show (p^n) • x.val = 0 from x.property,map_zero]⟩
  left_inv x := Subtype.ext (e.symm_apply_apply x.val)
  right_inv x := Subtype.ext (e.apply_symm_apply x.val)
  map_add' x y := Subtype.ext (map_add e x.val y.val)

noncomputable def transferred (e : Y ≃+ X) (B : LayerCoordinates p (Fin 4) X) :
    LayerCoordinates p (Fin 4) Y where
  coord n hn := (layerTransfer e p n).trans (B.coord n hn)
  compatible m n hm hmn x y eq := B.compatible m n hm hmn (layerTransfer e p n x)
    (layerTransfer e p m y) (by
      change (p^(n-m)) • e x.val = e y.val
      rw [← map_nsmul,eq])

theorem transferred_matrix (e : Y ≃+ X) (B : LayerCoordinates p (Fin 4) X)
    (σ : Δ) (τ : Γ) (h : ∀ x : Y, e (σ • x) = τ • e x) :
    LayerCoordinates.representation Δ (transferred e B) σ =
      LayerCoordinates.representation Γ B τ := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply padic_ext_positive
  intro n hn
  obtain ⟨x,hx⟩ := ((transferred e B).coord n hn).surjective (Pi.single j 1)
  let y : killedBy Y p n := ⟨σ • x.val,by
    change (p^n) • (σ • x.val) = 0
    rw [smul_comm,show (p^n) • x.val = 0 from x.property,smul_zero]⟩
  have hy := LayerCoordinates.representation_apply Δ (transferred e B) n hn σ x y rfl
  have hz := LayerCoordinates.representation_apply Γ B n hn τ (layerTransfer e p n x)
    (layerTransfer e p n y) (h x.val).symm
  have hx' : B.coord n hn (layerTransfer e p n x) = Pi.single j 1 := hx
  rw [hx,mulVec_single_one] at hy
  rw [hx',mulVec_single_one] at hz
  exact congrFun (hy.trans hz.symm) i

theorem transferred_image (e : Y ≃+ X) (B : LayerCoordinates p (Fin 4) X) (H : Subgroup Γ)
    (forth : ∀ σ : Δ, ∃ τ ∈ H, ∀ x : Y, e (σ • x) = τ • e x)
    (back : ∀ τ ∈ H, ∃ σ : Δ, ∀ x : Y, e (σ • x) = τ • e x) :
    (LayerCoordinates.representation Δ (transferred e B)).range =
      H.map (LayerCoordinates.representation Γ B) := by
  ext g
  constructor
  · rintro ⟨σ,rfl⟩
    obtain ⟨τ,hτ,eq⟩ := forth σ
    exact ⟨τ,hτ,(transferred_matrix e B σ τ eq).symm⟩
  · rintro ⟨τ,hτ,rfl⟩
    obtain ⟨σ,eq⟩ := back τ hτ
    exact ⟨σ,transferred_matrix e B σ τ eq⟩

end Q473Plus.Surface

