import Q484.Signed.KummerLocalFormula

namespace Q484.Signed
open scoped TensorProduct

variable {G D E L P : Type*} [Group G] [Group D] [AddCommGroup E] [AddCommGroup L]
  [DistribMulAction D L] [AddCommGroup P]

noncomputable def primaryPlaceMap (p : ℕ) (inc : E →+ L) : galoisPrimary p E →+ galoisPrimary p L :=
  (inc.comp (galoisPrimary p E).subtype).codRestrict (galoisPrimary p L) (by
    intro x
    obtain ⟨n,hn⟩ := x.property
    refine ⟨n,?_⟩
    change p ^ n • inc x.val = 0
    rw [← map_nsmul,hn,map_zero])

theorem local_kummer_restriction (p : ℕ) [Fact p.Prime]
    (res : D →* G) (inc : E →+ L)
    (point : P →+ L) (hinj : Function.Injective point)
    (fixed : ∀ x : L, x ∈ point.range ↔ ∀ g : D, g • x = x)
    (divide : ∀ (n : ℕ) x, ∃ y : L, p ^ n • y = point x) :
    letI := galoisPrimaryAction p L D
    let loc := fun c : G → galoisPrimary p E =>
      (QuotientAddGroup.mk' (signedCoboundary D (galoisPrimary p L)).range)
        (fun d => primaryPlaceMap p inc (c (res d)))
    ∃ f : (P ⊗[ℤ] kummerPrimary p) →+ ((D → galoisPrimary p L) ⧸
        (signedCoboundary D (galoisPrimary p L)).range),
      ∀ (c : G → galoisPrimary p E) (n : ℕ) (x : P) (y : L), p ^ (n : ℕ) • y = point x →
        (∀ g : D, inc (c (res g) : galoisPrimary p E).val = g • y - y) →
        loc c = f (x ⊗ₜ[ℤ] kummerFraction p n) := by
  letI := galoisPrimaryAction p L D
  obtain ⟨f,hf⟩ := local_kummer_primary_formula (G := D) p point hinj fixed divide
  refine ⟨f,?_⟩
  intro c n x y hy hc
  exact hf n x y (fun d => primaryPlaceMap p inc (c (res d))) hy hc

theorem local_restricted_classes (p : ℕ) [Fact p.Prime]
    (res : D →* G) (inc : E →+ L)
    (point : P →+ L) (hinj : Function.Injective point)
    (fixed : ∀ x : L, x ∈ point.range ↔ ∀ g : D, g • x = x)
    (divide : ∀ (n : ℕ) x, ∃ y : L, p ^ n • y = point x) :
    letI := galoisPrimaryAction p L D
    let loc := fun c : G → galoisPrimary p E =>
      (QuotientAddGroup.mk' (signedCoboundary D (galoisPrimary p L)).range)
        (fun d => primaryPlaceMap p inc (c (res d)))
    ∃ f : (P ⊗[ℤ] kummerPrimary p) →+ ((D → galoisPrimary p L) ⧸
        (signedCoboundary D (galoisPrimary p L)).range),
      (∀ (c : G → galoisPrimary p E) (n : ℕ) (x : P) (y : L), p ^ n • y = point x →
        (∀ g : D, inc (c (res g)).val = g • y - y) →
        loc c = f (x ⊗ₜ[ℤ] kummerFraction p n)) ∧
      ∀ x n, ∃ (y : L) (c : D → galoisPrimary p L), p ^ n • y = point x ∧
        (∀ g : D, (c g).val = g • y - y) ∧
        QuotientAddGroup.mk c = f (x ⊗ₜ[ℤ] kummerFraction p n) := by
  letI := galoisPrimaryAction p L D
  obtain ⟨f,hf⟩ := local_kummer_primary_formula (G := D) p point hinj fixed divide
  refine ⟨f,fun c n x y hy hc => hf n x y (fun d => primaryPlaceMap p inc (c (res d))) hy hc,?_⟩
  intro x n
  obtain ⟨y,hy⟩ := divide n x
  have tors (g : D) : g • y - y ∈ galoisPrimary p L := by
    refine ⟨n,?_⟩
    rw [smul_sub,smul_comm (p ^ n) g,hy,(fixed _).mp ⟨x,rfl⟩ g,sub_self]
  exact ⟨y,fun g => ⟨_,tors g⟩,hy,fun _ => rfl,hf n x y _ hy (fun _ => rfl)⟩

end Q484.Signed
