import Q484.Compression.BoxCount

namespace Q484.Compression
open Q484.Smooth
noncomputable section

variable {σ : Type*} [Fintype σ] [DecidableEq σ]

def taylorReindex (G : Type*) (full : Finset σ) (m J : ℕ) :
    ((↥full → G) × RetainedBox full m J) ≃
      (↥full → G × Fin m) × JetIndex (fullᶜ).card J :=
  (Equiv.prodCongr (Equiv.refl (↥full → G)) (retainedBoxEquiv full m J)).trans
    { toFun := fun x => (fun i => (x.1 i, x.2.1 i), x.2.2)
      invFun := fun y => (fun i => (y.1 i).1, (fun i => (y.1 i).2, y.2))
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

variable {G : Type*} {full : Finset σ} {m J : ℕ}

@[simp] theorem taylorReindex_fst (x : (↥full → G) × RetainedBox full m J) (i : ↥full) :
    (taylorReindex G full m J x).1 i = (x.1 i, (retainedBoxEquiv full m J x.2).1 i) := rfl

@[simp] theorem taylorReindex_snd (x : (↥full → G) × RetainedBox full m J) :
    (taylorReindex G full m J x).2 = (retainedBoxEquiv full m J x.2).2 := rfl

@[simp] theorem retainedBoxEquiv_full_val (a : RetainedBox full m J) (i : ↥full) :
    ((retainedBoxEquiv full m J a).1 i).val = a.val.val i.val := rfl

@[simp] theorem retainedBoxEquiv_proper_val (a : RetainedBox full m J)
    (j : Fin (fullᶜ).card) :
    (retainedBoxEquiv full m J a).2.val j =
      a.val.val ((Finset.equivFin fullᶜ).symm j).val := rfl

@[simp] theorem taylorReindex_symm_fst
    (y : (↥full → G × Fin m) × JetIndex (fullᶜ).card J) (i : ↥full) :
    ( (taylorReindex G full m J).symm y).1 i = (y.1 i).1 := rfl

@[simp] theorem taylorReindex_symm_snd
    (y : (↥full → G × Fin m) × JetIndex (fullᶜ).card J) :
    ((taylorReindex G full m J).symm y).2 =
      (retainedBoxEquiv full m J).symm (fun i => (y.1 i).2, y.2) := rfl

end
end Q484.Compression
