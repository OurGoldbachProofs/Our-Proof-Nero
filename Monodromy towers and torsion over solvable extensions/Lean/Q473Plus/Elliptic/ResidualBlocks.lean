import Q473Plus.WordResidual
import Q473Plus.Surface.BlockForm

noncomputable section
namespace Q473Plus.Elliptic
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge
open Q473Plus.Surface Exact.Words Matrix

def pairCoords (R : Type*) [CommRing R] (n : ℕ) :
    (Fin (2*n) → R) ≃ₗ[R] ((Fin n → R) × (Fin n → R)) :=
  (blockVector R n).trans {
    toFun := fun x => (x ∘ Sum.inr,x ∘ Sum.inl)
    invFun := fun y => Sum.elim y.2 y.1
    left_inv := by intro x; funext i; cases i <;> rfl
    right_inv := by intro x; rfl
    map_add' := by intro x y; rfl
    map_smul' := by intro c x; rfl }

theorem pairCoords_form {R : Type*} [CommRing R] {n : ℕ} (x y : Fin (2*n) → R) :
    blockForm R n x y = splitPair (pairCoords R n x) (pairCoords R n y) := by
  change (J (Fin n) R).toBilin' (blockVector R n x) (blockVector R n y) =
    splitPair ((blockVector R n x) ∘ Sum.inr,(blockVector R n x) ∘ Sum.inl)
      ((blockVector R n y) ∘ Sum.inr,(blockVector R n y) ∘ Sum.inl)
  rw [Matrix.toBilin'_apply',J,Matrix.fromBlocks_mulVec]
  simp [Matrix.neg_mulVec,dotProduct,Fintype.sum_sum_type,Finset.sum_neg_distrib,
    splitPair,sub_eq_add_neg,add_comm]

def blockInclusion (R : Type*) [CommRing R] (n : ℕ) :
    blockGSp R n →* Matrix.GeneralLinearGroup (Fin (2*n)) R :=
  (blockGL R n).symm.toMonoidHom.comp (blockGSp R n).subtype

variable {n l : ℕ} [Fact l.Prime] {F : ℕ → Type*} [∀ i, Group (F i)]

@[instance_reducible] def pairAction (j : F l →* Matrix.GeneralLinearGroup (Fin (2*n)) ℤ_[l]) :
    MulAction (F l) ((Fin n → ZMod (l^1)) × (Fin n → ZMod (l^1))) := by
  let c := pairCoords (ZMod (l^1)) n
  let f := PadicInt.toZModPow (p := l) 1
  let m (g : F l) := f.mapMatrix (j g).val
  have one : m 1 = 1 := by unfold m; rw [map_one,Units.val_one,map_one]
  have mul (g h : F l) : m (g*h) = m g * m h := by
    unfold m
    rw [map_mul,Units.val_mul,map_mul]
  exact {
    smul := fun g x => c ((m g).mulVec (c.symm x))
    one_smul := fun x => by
      change c ((m 1).mulVec (c.symm x)) = x
      rw [one,one_mulVec,LinearEquiv.apply_symm_apply]
    mul_smul := fun g h x => by
      change c ((m (g*h)).mulVec (c.symm x)) =
        c ((m g).mulVec (c.symm (c ((m h).mulVec (c.symm x)))))
      rw [mul,LinearEquiv.symm_apply_apply,mulVec_mulVec] }

theorem wordResidual_blocks {K : Type} [Field K] (A : AbelianVariety K)
    (ρ : (AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) →* ∀ i, F i)
    (C : LayerCoordinates l (Fin (2*n)) A.Points)
    (b : F l →* blockGSp ℤ_[l] n) (sur : Function.Surjective b)
    (compat : ((blockInclusion ℤ_[l] n).comp b).comp ((Pi.evalMonoidHom F l).comp ρ) =
      LayerCoordinates.representation (Gal K) C) :
    wordResidual n A l ρ := by
  let j := (blockInclusion ℤ_[l] n).comp b
  let c := pairCoords (ZMod (l^1)) n
  let d := pairCoords ℤ_[l] n
  let f := PadicInt.toZModPow (p := l) 1
  refine ⟨pairAction (F := F) j,(C.coord 1 (by decide)).trans c.toAddEquiv,?_,?_⟩
  · intro σ x y h
    have eq := LayerCoordinates.representation_apply (Gal K) C 1 (by decide) σ x y h
    have same : j (ρ σ l) = LayerCoordinates.representation (Gal K) C σ :=
      DFunLike.congr_fun compat σ
    change c (C.coord 1 (by decide) y) =
      c (((j (ρ σ l)).val.map f).mulVec (c.symm (c (C.coord 1 (by decide) x))))
    rw [same,LinearEquiv.symm_apply_apply]
    exact congrArg c eq.symm
  · intro e he
    let E := (d.trans e).trans d.symm
    have pres (x y) : blockForm ℤ_[l] n (E x) (E y) = blockForm ℤ_[l] n x y := by
      rw [pairCoords_form,pairCoords_form]
      change splitPair (d (d.symm (e (d x)))) (d (d.symm (e (d y)))) = splitPair (d x) (d y)
      rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply,he]
    obtain ⟨z,hz⟩ := blockForm_full ℤ_[l] n E pres
    obtain ⟨g,rfl⟩ := sur z
    refine ⟨g,?_⟩
    intro x
    obtain ⟨v,rfl⟩ := d.surjective x
    have reduced (u : Fin (2*n) → ℤ_[l]) : reducePair f (d u) = c (f ∘ u) := rfl
    have act : (j g).val.mulVec v = d.symm (e (d v)) := hz v
    have eq : ((j g).val.map f).mulVec (f ∘ v) = f ∘ (d.symm (e (d v))) := by
      rw [← act]
      funext i
      simp [Matrix.mulVec,dotProduct]
    change c (((j g).val.map f).mulVec (c.symm (reducePair f (d v)))) = reducePair f (e (d v))
    rw [reduced,LinearEquiv.symm_apply_apply,eq,← reduced,LinearEquiv.apply_symm_apply]

end Q473Plus.Elliptic
