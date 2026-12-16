import Q484.Height.PullbackSection
import Q484.Height.SectionEquivariance

namespace Q484.Height

variable {A T M Γ : Type} [AddCommGroup A] [AddCommGroup T] [AddCommGroup M]
  [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ T] (N : ℕ) (P : A)

abbrev PullIndex := {q : A // N • q = P}

def pullIndexTranslate (base : ∀ g : Γ, g • P = P) (g : Γ) (q : PullIndex N P) :
    PullIndex N P :=
  ⟨g • q.val, by rw [← smul_comm g N, q.property, base]⟩

def pullBaseMap (g : Γ) : A →+ A where
  toFun a := g • a
  map_zero' := smul_zero _
  map_add' _ _ := smul_add _ _ _

variable {H : PullIndex N P → Type} [∀ r, AddCommGroup (H r)]
  (π : ∀ r, H r →+ A) (φ : ∀ r, nPullback N (π r) ≃+ T)

def sectionPull (q : PullIndex N P) : killedBy N A →+ killedBy N T :=
  (torsionProjection N (φ q).toAddMonoidHom).comp (pullbackSection N (π q))

theorem sectionPull_right (p : T →+ A)
    (overBase : ∀ r x, p (φ r x) = nPullbackPr N (π r) x)
    (q : PullIndex N P) (a : killedBy N A) :
    torsionProjection N p (sectionPull N P π φ q a) = a :=
  Subtype.ext (overBase q (pullbackSection N (π q) a).val)

variable (q : PullIndex N P) (base : ∀ g : Γ, g • P = P)
  (i : M →+ T) (e : killedBy N A →+ (killedBy N A →+ killedBy N M))
  (lift : ∀ g : Γ, H q →+ H (pullIndexTranslate N P base g q))
  (comm : ∀ (g : Γ) h, g • π q h = π (pullIndexTranslate N P base g q) (lift g h))
  (equiv : ∀ (g : Γ) x, g • φ q x =
    φ (pullIndexTranslate N P base g q)
      (nPullbackMap N (π q) _ (pullBaseMap g) (lift g) (comm g) x))

include equiv in
theorem sectionPull_transport (g : Γ) (a : killedBy N A) :
    torsionTranslate N g (sectionPull N P π φ q a) =
      sectionPull N P π φ (pullIndexTranslate N P base g q) (torsionTranslate N g a) := by
  have hn := pullbackSection_natural N (π q) (π (pullIndexTranslate N P base g q))
    (pullBaseMap g) (lift g) (comm g) a
  apply Subtype.ext
  exact (equiv g (pullbackSection N (π q) a).val).trans
    (congrArg (φ (pullIndexTranslate N P base g q)) (congrArg Subtype.val hn))

include equiv in
theorem sectionPull_jump
    (diff : ∀ (r : PullIndex N P) (t : killedBy N A), r.val - q.val = t.val →
      ∀ a, sectionPull N P π φ r a - sectionPull N P π φ q a = torsionProjection N i (e a t))
    (g : Γ) (a : killedBy N A) :
    torsionTranslate N g (sectionPull N P π φ q a) -
      sectionPull N P π φ q (torsionTranslate N g a) =
    torsionProjection N i (e (torsionTranslate N g a) (divisionJump N P q.val q.property base g)) := by
  rw [sectionPull_transport N P π φ q base lift comm equiv]
  exact diff _ _ rfl _

end Q484.Height
