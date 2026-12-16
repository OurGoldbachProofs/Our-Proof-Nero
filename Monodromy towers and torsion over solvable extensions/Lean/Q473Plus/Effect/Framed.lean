import Q473Plus.Effect.Presentation
import Q473Plus.Effect.Search
namespace Q473Plus.Effect.Atlas
variable {k Y P X U : Type*} [Field k] [AddCommGroup U] [Module k U]
    {V : Y → Type*} [∀ y, AddCommGroup (V y)] [∀ y, Module k (V y)]

structure OrbitChecks (valid : P → Prop) (image : X → Prop)
    (orbit : P → P → Prop) (rel : P → X → Prop) : Prop where
  source : ∀ p x, rel p x → valid p
  target : ∀ p x, rel p x → image x
  full : ∀ p, valid p → ∃ x, rel p x
  covered : ∀ x, image x → ∃ p, rel p x
  single : ∀ p x y, rel p x → rel p y → x = y
  transport : ∀ p q x, rel p x → orbit p q → rel q x
  fiber : ∀ p q x, rel p x → rel q x → orbit p q

theorem OrbitChecks.separates {valid : P → Prop} {image : X → Prop}
    {orbit : P → P → Prop} {rel : P → X → Prop} (h : OrbitChecks valid image orbit rel) :
    Separates orbit rel := by
  intro p q x y hp hq
  constructor
  · rintro rfl
    exact h.fiber _ _ _ hp hq
  · intro he
    exact h.single _ _ _ (h.transport _ _ _ hp he) hq

def framed (embed : ∀ y, (V y ≃ₗ[k] U) → P) (encode : Y → X) (p : P) (x : X) : Prop :=
  ∃ y, ∃ f : V y ≃ₗ[k] U, embed y f = p ∧ encode y = x

theorem frame_checks (embed : ∀ y, (V y ≃ₗ[k] U) → P) (encode : Y → X)
    (hinj : Function.Injective encode) (frames : ∀ y, Nonempty (V y ≃ₗ[k] U))
    (orbit : P → P → Prop)
    (change : ∀ y f (g : U ≃ₗ[k] U), orbit (embed y f) (embed y (f.trans g)))
    (reflect : ∀ y f p, orbit (embed y f) p → ∃ g : U ≃ₗ[k] U, embed y (f.trans g) = p)
    (forget : ∀ y z f g, embed y f = embed z g → y = z) :
    OrbitChecks (fun p => ∃ y f, embed y f = p) (fun x => x ∈ Set.range encode) orbit
      (framed embed encode) := by
  constructor
  · rintro _ _ ⟨y,f,rfl,rfl⟩
    exact ⟨y,f,rfl⟩
  · rintro _ _ ⟨y,f,rfl,rfl⟩
    exact ⟨y,rfl⟩
  · rintro _ ⟨y,f,rfl⟩
    exact ⟨_,y,f,rfl,rfl⟩
  · rintro _ ⟨y,rfl⟩
    obtain ⟨f⟩ := frames y
    exact ⟨_,y,f,rfl,rfl⟩
  · rintro _ _ _ ⟨y,f,rfl,rfl⟩ ⟨z,g,h,rfl⟩
    exact congrArg encode (forget y z f g h.symm)
  · rintro _ q _ ⟨y,f,rfl,rfl⟩ h
    obtain ⟨g,hg⟩ := reflect y f q h
    exact ⟨y,f.trans g,hg,rfl⟩
  · rintro _ _ _ ⟨y,f,rfl,rfl⟩ ⟨z,g,rfl,h⟩
    obtain rfl := hinj h
    have e : f.trans (f.symm.trans g) = g := by ext; simp
    simpa only [e] using change _ f (f.symm.trans g)

end Q473Plus.Effect.Atlas

