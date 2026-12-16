import Q484.Crystal.TraceKernelFactor

open CategoryTheory AlgebraicGeometry
namespace Q484.Crystal
universe u
open scoped TensorProduct
set_option maxHeartbeats 1200000

variable {k D H : Type u} [Field k] [CommRing D] [CommRing H]
    [Algebra k D] [Algebra k H] {X : Scheme.{u}}

theorem trace_kernel_tensor_point (ι : Spec (.of D) ⟶ X) [Mono ι]
    (tors : Spec (.of H) ⟶ X) (β : X ⟶ X)
    (f : D →ₐ[k] H) (hf : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ι = tors ≫ β)
    (d : D →ₐ[k] D ⊗[k] D) (m : H →ₐ[k] H ⊗[k] H)
    {T : Type u} [CommRing T] [Algebra k T] (x y : H →ₐ[k] T)
    (add : (Spec (.of T) ⟶ X) → (Spec (.of T) ⟶ X) → (Spec (.of T) ⟶ X))
    (hm : Spec.map (CommRingCat.ofHom
      ((Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _)).comp m).toRingHom) ≫ tors =
      add (Spec.map (CommRingCat.ofHom x.toRingHom) ≫ tors)
        (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ tors))
    (hd : ∀ a b : D →ₐ[k] T, Spec.map (CommRingCat.ofHom
      ((Algebra.TensorProduct.lift a b (fun _ _ => mul_comm _ _)).comp d).toRingHom) ≫ ι =
      add (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ ι)
        (Spec.map (CommRingCat.ofHom b.toRingHom) ≫ ι))
    (hβ : add (Spec.map (CommRingCat.ofHom x.toRingHom) ≫ tors)
        (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ tors) ≫ β =
      add (Spec.map (CommRingCat.ofHom x.toRingHom) ≫ tors ≫ β)
        (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ tors ≫ β)) :
    ∀ r, Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _) (m (f r)) =
      Algebra.TensorProduct.lift (x.comp f) (y.comp f) (fun _ _ => mul_comm _ _) (d r) := by
  have eq (v : H →ₐ[k] T) :
      Spec.map (CommRingCat.ofHom (v.comp f).toRingHom) ≫ ι =
        Spec.map (CommRingCat.ofHom v.toRingHom) ≫ tors ≫ β := by
    change Spec.map (CommRingCat.ofHom f.toRingHom ≫ CommRingCat.ofHom v.toRingHom) ≫ ι = _
    rw [Spec.map_comp,Category.assoc,hf]
  let a := (Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _)).comp m
  let b := (Algebra.TensorProduct.lift (x.comp f) (y.comp f) (fun _ _ => mul_comm _ _)).comp d
  have h : CommRingCat.ofHom (a.comp f).toRingHom = CommRingCat.ofHom b.toRingHom := by
    apply Spec.map_injective
    apply (cancel_mono ι).mp
    rw [eq,← Category.assoc]
    unfold a b
    rw [hm,hβ,hd,eq,eq]
  exact fun r => ConcreteCategory.congr_hom h r

theorem trace_kernel_tensor (ι : Spec (.of D) ⟶ X) [Mono ι]
    (tors : Spec (.of H) ⟶ X) (β : X ⟶ X)
    (f : D →ₐ[k] H) (hf : Spec.map (CommRingCat.ofHom f.toRingHom) ≫ ι = tors ≫ β)
    (d : D →ₐ[k] D ⊗[k] D) (m : H →ₐ[k] H ⊗[k] H)
    (add : ∀ (T : Type u) [CommRing T] [Algebra k T],
      (Spec (.of T) ⟶ X) → (Spec (.of T) ⟶ X) → (Spec (.of T) ⟶ X))
    (hm : ∀ (T : Type u) [CommRing T] [Algebra k T] (x y : H →ₐ[k] T),
      Spec.map (CommRingCat.ofHom
        ((Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _)).comp m).toRingHom) ≫ tors =
        add T (Spec.map (CommRingCat.ofHom x.toRingHom) ≫ tors)
          (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ tors))
    (hd : ∀ (T : Type u) [CommRing T] [Algebra k T] (a b : D →ₐ[k] T),
      Spec.map (CommRingCat.ofHom
        ((Algebra.TensorProduct.lift a b (fun _ _ => mul_comm _ _)).comp d).toRingHom) ≫ ι =
        add T (Spec.map (CommRingCat.ofHom a.toRingHom) ≫ ι)
          (Spec.map (CommRingCat.ofHom b.toRingHom) ≫ ι))
    (hβ : ∀ (T : Type u) [CommRing T] [Algebra k T] (x y : H →ₐ[k] T),
      add T (Spec.map (CommRingCat.ofHom x.toRingHom) ≫ tors)
        (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ tors) ≫ β =
      add T (Spec.map (CommRingCat.ofHom x.toRingHom) ≫ tors ≫ β)
        (Spec.map (CommRingCat.ofHom y.toRingHom) ≫ tors ≫ β)) :
    ∀ r, m (f r) = Algebra.TensorProduct.map f f (d r) := by
  let x : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeLeft
  let y : H →ₐ[k] H ⊗[k] H := Algebra.TensorProduct.includeRight
  have left (t : H ⊗[k] H) : Algebra.TensorProduct.lift x y (fun _ _ => mul_comm _ _) t = t := by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero]
    | add a b ha hb => rw [map_add,ha,hb]
    | tmul a b =>
      change (a ⊗ₜ[k] (1:H)) * ((1:H) ⊗ₜ[k] b) = a ⊗ₜ[k] b
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  have right (t : D ⊗[k] D) :
      Algebra.TensorProduct.lift (x.comp f) (y.comp f) (fun _ _ => mul_comm _ _) t =
        Algebra.TensorProduct.map f f t := by
    induction t using TensorProduct.induction_on with
    | zero => rw [map_zero,map_zero]
    | add a b ha hb => rw [map_add,map_add,ha,hb]
    | tmul a b =>
      change (f a ⊗ₜ[k] (1:H)) * ((1:H) ⊗ₜ[k] f b) = f a ⊗ₜ[k] f b
      rw [Algebra.TensorProduct.tmul_mul_tmul,mul_one,one_mul]
  intro r
  have h := trace_kernel_tensor_point ι tors β f hf d m x y (add (H ⊗[k] H))
    (hm _ x y) (hd _) (hβ _ x y) r
  rwa [left,right] at h

end Q484.Crystal
