import Q484.Crystal.TraceKernelQuotientIso
import Q484.Crystal.TraceFiniteFlatKernel

open CategoryTheory AlgebraicGeometry IsLocalRing
namespace Q484.Crystal
universe u
set_option maxHeartbeats 2400000

theorem trace_special_quotient {k : Type u} [Field k] {X Y U V K A : Scheme.{u}}
    (b : X ⟶ Spec (.of k)) (c : Y ⟶ Spec (.of k))
    (O : Spec (.of k) ⟶ X) (O' : Spec (.of k) ⟶ Y)
    (π : X ⟶ U) [Mono π] (π' : Y ⟶ V) (m : U ⟶ V)
    (f : X ⟶ Y) [Epi f] (β : X ⟶ X) [Epi β]
    (square : π ≫ m = f ≫ π') (fb : f ≫ c = b) (βb : β ≫ b = b)
    (fo : O ≫ f = O') (βo : O ≫ β = O)
    (i : K ⟶ X) (j : A ⟶ X)
    (matchKernel : ∃ e : K ≅ A, e.hom ≫ j ≫ π = i ≫ π)
    (k₁ : IsPullback i (i ≫ b) f O') (k₂ : IsPullback j (j ≫ b) β O)
    (uf : TraceKillsKernel b i β O → ∃ a : Y ⟶ X, f ≫ a = β)
    (ug : TraceKillsKernel b j f O' → ∃ a : X ⟶ Y, β ≫ a = f) :
    ∃ e : Y ≅ X, f ≫ e.hom = β ∧ e.hom ≫ b = c ∧ O' ≫ e.hom = O ∧
      π ≫ m = β ≫ e.inv ≫ π' := by
  obtain ⟨h,hh⟩ := matchKernel
  have h' : h.hom ≫ j = i := (cancel_mono π).mp (by rw [Category.assoc,hh])
  obtain ⟨e,he,_⟩ := trace_kernel_quotient_iso_epi b i j f β O' O h h' k₁.w k₂.w uf ug
  obtain ⟨base,unit⟩ := trace_quotient_iso_base_zero e he (fb.trans βb.symm) O fo βo
  refine ⟨e,he,base,unit,?_⟩
  rw [square,← he,Category.assoc,e.hom_inv_id_assoc]

end Q484.Crystal
