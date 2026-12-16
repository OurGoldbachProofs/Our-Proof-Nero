import Q484.Rank.ExtensionSquare

namespace Q484.Rank
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

variable {K : Type} [Field K] {A B : AbelianVariety K}

theorem extensionPullback (G : VectorExtension A) (f : B.variety ⟶ A.variety) [IsMonHom f] :
    ∃ (F : VectorExtension B) (q : F.total ⟶ G.total),
      IsMonHom q ∧ IsPullback F.projection q f G.projection := by
  obtain ⟨P,grp,comm,p,q,hp,hq,h⟩ := extensionSquare G f
  obtain ⟨hsm,ho,hft,hqc,hsep⟩ := extensionSquare_properties G f p q h
  have hk (T : Over (Spec (.of K))) (v : Fin G.degree → Γ(T.left, ⊤)) :
      (1 : T ⟶ B.variety) ≫ f = (G.kernel T v).toMul ≫ G.projection := by
    rw [MonObj.one_comp]
    exact congrArg Additive.toMul ((G.exactness T (G.kernel T v)).mpr ⟨v,rfl⟩).symm
  let k (T : Over (Spec (.of K))) : (Fin G.degree → Γ(T.left, ⊤)) →+ schemePoints P T :=
    { toFun := fun v => Additive.ofMul (h.lift _ _ (hk T v))
      map_zero' := by
        apply Additive.toMul.injective
        change h.lift _ _ (hk T 0) = (1 : T ⟶ P)
        apply h.hom_ext
        · rw [h.lift_fst, MonObj.one_comp]
        · rw [h.lift_snd, MonObj.one_comp, map_zero]
          rfl
      map_add' := by
        intro v w
        apply Additive.toMul.injective
        change h.lift _ _ (hk T (v+w)) = h.lift _ _ (hk T v) * h.lift _ _ (hk T w)
        apply h.hom_ext
        · rw [MonObj.mul_comp, h.lift_fst, h.lift_fst, h.lift_fst, one_mul]
        · rw [MonObj.mul_comp, h.lift_snd, h.lift_snd, h.lift_snd, map_add]
          rfl }
  have kp (T) (v) : (k T v).toMul ≫ p = 1 := h.lift_fst _ _ (hk T v)
  have kq (T) (v) : (k T v).toMul ≫ q = (G.kernel T v).toMul := h.lift_snd _ _ (hk T v)
  have kn {T U : Over (Spec (.of K))} (u : U ⟶ T) (v : Fin G.degree → Γ(T.left, ⊤)) :
      restrictPoints P u (k T v) = k U (fun i => u.left.appTop (v i)) := by
    apply Additive.toMul.injective
    change u ≫ (k T v).toMul = _
    apply h.hom_ext
    · rw [Category.assoc, kp, kp, MonObj.comp_one]
    · rw [Category.assoc, kq, kq]
      exact congrArg Additive.toMul (G.natural u v)
  have ki (T) : Function.Injective (k T) := by
    intro v w he
    apply G.faithful T
    apply Additive.toMul.injective
    rw [← kq, ← kq, he]
  have ke (T) (x : schemePoints P T) :
      Additive.ofMul (x.toMul ≫ p) = 0 ↔ x ∈ (k T).range := by
    constructor
    · intro hx
      change x.toMul ≫ p = 1 at hx
      have he : Additive.ofMul ((x.toMul ≫ q) ≫ G.projection) = 0 := by
        change (x.toMul ≫ q) ≫ G.projection = 1
        rw [Category.assoc, ← h.w, ← Category.assoc, hx, MonObj.one_comp]
      obtain ⟨v,hv⟩ := (G.exactness T (Additive.ofMul (x.toMul ≫ q))).mp he
      refine ⟨v, Additive.toMul.injective ?_⟩
      apply h.hom_ext
      · rw [kp, hx]
      · rw [kq, hv]
        rfl
    · rintro ⟨v,rfl⟩
      rw [kp]
      rfl
  let F : VectorExtension B :=
    { total := P
      projection := p
      degree := G.degree
      kernel := k
      natural := kn
      faithful := ki
      additive := fun _ x y => MonObj.mul_comp x.toMul y.toMul p
      exactness := ke }
  exact ⟨F, q, hq, h⟩

theorem extensionLift (E : VectorExtension B) (G : VectorExtension A)
    (f : B.variety ⟶ A.variety) [IsMonHom f] (hE : E.universal) :
    ∃ j : E.total ⟶ G.total, IsMonHom j ∧ j ≫ G.projection = E.projection ≫ f := by
  obtain ⟨F,q,hq,h⟩ := extensionPullback G f
  obtain ⟨u,⟨hu,ha⟩,_⟩ := hE F
  have : IsMonHom u := isMonHom_of_additive u ha
  refine ⟨u ≫ q, inferInstance, ?_⟩
  rw [Category.assoc, ← h.w, ← Category.assoc, hu]

end Q484.Rank
