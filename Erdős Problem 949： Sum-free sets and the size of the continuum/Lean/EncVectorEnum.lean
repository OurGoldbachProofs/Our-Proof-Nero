import EncVectorPull
open FirstOrder FirstOrder.Language Erdos1127
open Erdos1127.L_ZFC Erdos1127.Model Erdos1127.Internal
open scoped FirstOrder
namespace E949.Enc.Colors
variable {M : Type*} [L_ZFC.Structure M] [M ⊨ ZFC]
    {n E f : M} {k : ℕ} (e : Fin k ≃ members n)

theorem enum_exists (wf : WellFounded (L_ZFC.Mem (M := M))) (hn : n ∈ₘ omegaM M) :
    ∃ k : ℕ, Nonempty (Fin k ≃ members n) := by
  have fin : IsFiniteM n := ⟨n,hn,cardEqM_refl n⟩
  let _ : Fintype (members n) := ((finite_absolute wf n).mp fin).fintype
  exact ⟨_,⟨(Fintype.equivFin (members n)).symm⟩⟩

noncomputable def enum_bij (hf : IsBijM f n E) : Fin k ≃ members E := by
  let g : Fin k → members E := fun i => ⟨f ⬝ₘ enumIdx e i,appM_mem hf.1.1 (e i).property⟩
  apply Equiv.ofBijective g
  constructor
  · intro a b h
    exact enum_inj e (hf.1.2 _ (e a).property _ (e b).property (congrArg Subtype.val h))
  · intro y
    obtain ⟨x,hx,he⟩ := hf.2 _ y.property
    obtain ⟨i,rfl⟩ := (Set.ext_iff.mp (enum_range e) x).mpr hx
    exact ⟨i,Subtype.ext he⟩

theorem enum_bij_apply (hf : IsBijM f n E) (i : Fin k) :
    (f ⬝ₘ enumIdx e i) = enumIdx (enum_bij e hf) i := rfl

theorem enum_transport (hf : IsBijM f n E) :
    ∃ e' : Fin k ≃ members E, ∀ i, (f ⬝ₘ enumIdx e i) = enumIdx e' i :=
  ⟨enum_bij e hf,enum_bij_apply e hf⟩

#print axioms enum_transport
end E949.Enc.Colors
