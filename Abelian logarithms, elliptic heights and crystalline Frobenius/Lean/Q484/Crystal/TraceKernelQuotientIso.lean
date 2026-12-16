import Mathlib

open CategoryTheory
namespace Q484.Crystal
universe u v
variable {C : Type u} [Category.{v} C] {B X Y Z K L : C}

/-- A kernel is killed over the base if its composite factors through the
target zero section by the structure map of the kernel. -/
def TraceKillsKernel (π : X ⟶ B) (i : K ⟶ X) (f : X ⟶ Y) (O : B ⟶ Y) : Prop :=
  i ≫ f = (i ≫ π) ≫ O

theorem trace_kills_kernel_transport {π : X ⟶ B} {i : K ⟶ X} {j : L ⟶ X}
    {g : X ⟶ Z} {O : B ⟶ Z} (a : K ⟶ L) (ha : a ≫ j = i)
    (hg : TraceKillsKernel π j g O) : TraceKillsKernel π i g O := by
  unfold TraceKillsKernel at *
  rw [← ha,Category.assoc,hg]
  simp only [Category.assoc]

private theorem trace_quotient_iso_of_factors (f : X ⟶ Y) (g : X ⟶ Z)
    (a : Y ⟶ Z) (b : Z ⟶ Y) (ha : f ≫ a = g) (hb : g ≫ b = f)
    (hf : ∀ t : Y ⟶ Y, f ≫ t = f → t = 𝟙 Y)
    (hg : ∀ t : Z ⟶ Z, g ≫ t = g → t = 𝟙 Z)
    (hu : ∀ t : Y ⟶ Z, f ≫ t = g → t = a) :
    ∃! e : Y ≅ Z, f ≫ e.hom = g := by
  have hab : a ≫ b = 𝟙 Y := hf _ (by rw [← Category.assoc,ha,hb])
  have hba : b ≫ a = 𝟙 Z := hg _ (by rw [← Category.assoc,hb,ha])
  exact ⟨⟨a,b,hab,hba⟩,ha,fun e he => Iso.ext (hu e.hom he)⟩

/-- The admissible arrows can be taken to be homomorphisms over the base.
Only admissible quotient isomorphisms are compared in this version. -/
theorem trace_kernel_quotient_iso (π : X ⟶ B) (i : K ⟶ X) (j : L ⟶ X)
    (f : X ⟶ Y) (g : X ⟶ Z) (OY : B ⟶ Y) (OZ : B ⟶ Z)
    (h : K ≅ L) (hi : h.hom ≫ j = i)
    (hf : TraceKillsKernel π i f OY) (hg : TraceKillsKernel π j g OZ)
    (P : ∀ {U V : C}, (U ⟶ V) → Prop)
    (pid : ∀ U : C, P (𝟙 U))
    (pc : ∀ {U V W : C} {a : U ⟶ V} {b : V ⟶ W}, P a → P b → P (a ≫ b))

    (uf : TraceKillsKernel π i g OZ → ∃! a : Y ⟶ Z, P a ∧ f ≫ a = g)
    (ug : TraceKillsKernel π j f OY → ∃! b : Z ⟶ Y, P b ∧ g ≫ b = f)
    (uff : ∃! t : Y ⟶ Y, P t ∧ f ≫ t = f)
    (ugg : ∃! t : Z ⟶ Z, P t ∧ g ≫ t = g) :
    ∃! e : Y ≅ Z, P e.hom ∧ P e.inv ∧ f ≫ e.hom = g := by
  have hj : h.inv ≫ i = j := by rw [← hi,← Category.assoc,h.inv_hom_id,Category.id_comp]
  obtain ⟨a,⟨pa,ha⟩,hua⟩ := uf (trace_kills_kernel_transport h.hom hi hg)
  obtain ⟨b,⟨pb,hb⟩,_⟩ := ug (trace_kills_kernel_transport h.inv hj hf)
  have hab : a ≫ b = 𝟙 Y := uff.unique
    ⟨pc pa pb,by rw [← Category.assoc,ha,hb]⟩ ⟨pid Y,Category.comp_id f⟩
  have hba : b ≫ a = 𝟙 Z := ugg.unique
    ⟨pc pb pa,by rw [← Category.assoc,hb,ha]⟩ ⟨pid Z,Category.comp_id g⟩
  exact ⟨⟨a,b,hab,hba⟩,⟨pa,pb,ha⟩,fun e he => Iso.ext (hua e.hom ⟨he.1,he.2.2⟩)⟩
/-- For epimorphic quotient maps it suffices to supply the two cross-factorizations
for the given homomorphisms. No universality for arbitrary scheme maps is needed. -/
theorem trace_kernel_quotient_iso_epi (π : X ⟶ B) (i : K ⟶ X) (j : L ⟶ X)
    (f : X ⟶ Y) (g : X ⟶ Z) [Epi f] [Epi g] (OY : B ⟶ Y) (OZ : B ⟶ Z)
    (h : K ≅ L) (hi : h.hom ≫ j = i)
    (hf : TraceKillsKernel π i f OY) (hg : TraceKillsKernel π j g OZ)
    (uf : TraceKillsKernel π i g OZ → ∃ a : Y ⟶ Z, f ≫ a = g)
    (ug : TraceKillsKernel π j f OY → ∃ b : Z ⟶ Y, g ≫ b = f) :
    ∃! e : Y ≅ Z, f ≫ e.hom = g := by
  have hj : h.inv ≫ i = j := by rw [← hi,← Category.assoc,h.inv_hom_id,Category.id_comp]
  obtain ⟨a,ha⟩ := uf (trace_kills_kernel_transport h.hom hi hg)
  obtain ⟨b,hb⟩ := ug (trace_kills_kernel_transport h.inv hj hf)
  exact trace_quotient_iso_of_factors f g a b ha hb
    (fun _ ht => (cancel_epi f).mp (ht.trans (Category.comp_id f).symm))
    (fun _ ht => (cancel_epi g).mp (ht.trans (Category.comp_id g).symm))
    (fun _ ht => (cancel_epi f).mp (ht.trans ha.symm))

theorem trace_quotient_iso_base_zero {f : X ⟶ Y} {g : X ⟶ Z} [Epi f]
    (e : Y ≅ Z) (he : f ≫ e.hom = g) {πY : Y ⟶ B} {πZ : Z ⟶ B}
    (base : f ≫ πY = g ≫ πZ) (OX : B ⟶ X) {OY : B ⟶ Y} {OZ : B ⟶ Z}
    (zf : OX ≫ f = OY) (zg : OX ≫ g = OZ) :
    e.hom ≫ πZ = πY ∧ OY ≫ e.hom = OZ := by
  constructor
  · apply (cancel_epi f).mp
    rw [← Category.assoc,he,base]
  · rw [← zf,Category.assoc,he,zg]

end Q484.Crystal


