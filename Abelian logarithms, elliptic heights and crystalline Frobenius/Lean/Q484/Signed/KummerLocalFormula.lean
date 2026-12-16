import Q484.Signed.KummerDivision
import Q484.Signed.KummerCompatible
import Q484.Signed.KummerActual

namespace Q484.Signed
open scoped TensorProduct

variable {G E M P : Type*} [Group G] [AddCommGroup E] [DistribMulAction G E]
    [AddCommGroup M] [DistribMulAction G M] [AddCommGroup P]
    {p : ℕ} [Fact p.Prime]

theorem local_kummer_formula
    (D : KummerDivision p G M P E ⊤) :
    ∃ f : (P ⊗[ℤ] kummerPrimary p) →+ ((G → M) ⧸ (signedCoboundary G M).range),
      ∀ n x y (c : G → M), p ^ n • y = D.point x →
        (∀ g : G, D.tors (c g) = g • y - y) →
        QuotientAddGroup.mk c = f (x ⊗ₜ[ℤ] kummerFraction p n) := by
  obtain ⟨d,hz,hs,hd⟩ := D.compatible_classes
  obtain ⟨f,hf⟩ := kummerCompatible p d hz hs
  refine ⟨(⊤ : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range)).subtype.comp f,?_⟩
  intro n x y c hy hc
  rw [AddMonoidHom.comp_apply,hf]
  exact (hd n x y c hy hc).symm

theorem local_kummer_primary_formula (p : ℕ) [Fact p.Prime]
    (point : P →+ E) (hinj : Function.Injective point)
    (fixed : ∀ x : E, x ∈ point.range ↔ ∀ g : G, g • x = x)
    (divide : ∀ (n : ℕ) x, ∃ y : E, p ^ n • y = point x) :
    letI := galoisPrimaryAction p E G
    let M := ↥(galoisPrimary p E)
    ∃ f : (P ⊗[ℤ] kummerPrimary p) →+ ((G → M) ⧸ (signedCoboundary G M).range),
      ∀ n x y (c : G → M), p ^ n • y = point x →
        (∀ g : G, (c g).val = g • y - y) →
        QuotientAddGroup.mk c = f (x ⊗ₜ[ℤ] kummerFraction p n) := by
  letI := galoisPrimaryAction p E G
  exact local_kummer_formula (p := p) (G := G) (M := ↥(galoisPrimary p E))
    { tors := (galoisPrimary p E).subtype
      point := point
      tors_inj := Subtype.val_injective
      point_inj := hinj
      equivariant := galoisPrimary_equivariant p E G
      primary := galoisPrimary_range p E
      rational := fixed
      divide := divide
      local_mem := by intros; exact AddSubgroup.mem_top _ }

end Q484.Signed
