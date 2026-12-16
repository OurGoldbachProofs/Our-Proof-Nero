import Q473Plus.Surface.PullbackImage
namespace Q473Plus
open Surface Q473.PrimeBridge Q473.DepthBridge Matrix Q473.Main Q473.Variety Q473.Fields
variable {d : ℕ} {p : ℕ} [Fact p.Prime] {X Y Γ Δ : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Group Γ] [Group Δ] [DistribMulAction Γ X] [DistribMulAction Δ Y]
noncomputable def wordTransfer (e : Y ≃+ X) (B : LayerCoordinates p (Fin d) X) :
    LayerCoordinates p (Fin d) Y where
  coord n hn := (layerTransfer e p n).trans (B.coord n hn)
  compatible m n hm hmn x y eq := B.compatible m n hm hmn (layerTransfer e p n x)
    (layerTransfer e p m y) (by
      change (p^(n-m)) • e x.val = e y.val
      rw [← map_nsmul,eq])

theorem wordTransfer_matrix (e : Y ≃+ X) (B : LayerCoordinates p (Fin d) X)
    (σ : Δ) (τ : Γ) (h : ∀ x : Y, e (σ • x) = τ • e x) :
    LayerCoordinates.representation Δ (wordTransfer e B) σ =
      LayerCoordinates.representation Γ B τ := by
  apply Units.ext
  apply Matrix.ext
  intro i j
  apply padic_ext_positive
  intro n hn
  obtain ⟨x,hx⟩ := ((wordTransfer e B).coord n hn).surjective (Pi.single j 1)
  let y : killedBy Y p n := ⟨σ • x.val,by
    change (p^n) • (σ • x.val) = 0
    rw [smul_comm,show (p^n) • x.val = 0 from x.property,smul_zero]⟩
  have hy := LayerCoordinates.representation_apply Δ (wordTransfer e B) n hn σ x y rfl
  have hz := LayerCoordinates.representation_apply Γ B n hn τ (layerTransfer e p n x)
    (layerTransfer e p n y) (h x.val).symm
  have hx' : B.coord n hn (layerTransfer e p n x) = Pi.single j 1 := hx
  rw [hx,mulVec_single_one] at hy
  rw [hx',mulVec_single_one] at hz
  exact congrFun (hy.trans hz.symm) i

theorem wordTransfer_image (e : Y ≃+ X) (B : LayerCoordinates p (Fin d) X) (H : Subgroup Γ)
    (forth : ∀ σ : Δ, ∃ τ ∈ H, ∀ x : Y, e (σ • x) = τ • e x)
    (back : ∀ τ ∈ H, ∃ σ : Δ, ∀ x : Y, e (σ • x) = τ • e x) :
    (LayerCoordinates.representation Δ (wordTransfer e B)).range =
      H.map (LayerCoordinates.representation Γ B) := by
  ext g
  constructor
  · rintro ⟨σ,rfl⟩
    obtain ⟨τ,hτ,eq⟩ := forth σ
    exact ⟨τ,hτ,(wordTransfer_matrix e B σ τ eq).symm⟩
  · rintro ⟨τ,hτ,rfl⟩
    obtain ⟨σ,eq⟩ := back τ hτ
    exact ⟨σ,wordTransfer_matrix e B σ τ eq⟩


variable {K : Type} [Field K] (F : IntermediateField K (AlgebraicClosure K))
    {A : AbelianVariety K} (B : PullbackModel A (baseSpecMap F))

theorem word_pullback_image {p : ℕ} [Fact p.Prime] (C : LayerCoordinates p (Fin d) A.Points) :
    (LayerCoordinates.representation (Gal ↥F)
      (wordTransfer (B.geometricPoints (closureIso F)) C)).range =
      F.fixingSubgroup.map (LayerCoordinates.representation (Gal K) C) := by
  apply wordTransfer_image
  · intro σ
    obtain ⟨τ,hτ,he⟩ := closureIso_action F σ
    exact ⟨τ,hτ,moment_action F B σ τ he⟩
  · intro τ hτ
    obtain ⟨σ,he⟩ := closure_action_back F τ hτ
    exact ⟨σ,moment_action F B σ τ he⟩

end Q473Plus

