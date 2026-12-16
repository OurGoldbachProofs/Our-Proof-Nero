import Q484.Height.SectionPull

namespace Q484.Height

variable {A T M U V : Type} [AddCommGroup A] [AddCommGroup T] [AddCommGroup M]
  [AddCommGroup U] [AddCommGroup V]

def baerFibre (p : U →+ A) (s : V →+ A) : AddSubgroup (U × V) where
  carrier := {x | p x.1 = s x.2}
  zero_mem' := by change p 0 = s 0; simp
  add_mem' := by
    intro x y hx hy
    change p x.1 = s x.2 at hx
    change p y.1 = s y.2 at hy
    change p (x.1+y.1) = s (x.2+y.2)
    rw [map_add,map_add,hx,hy]
  neg_mem' := by
    intro x hx
    change p x.1 = s x.2 at hx
    change p (-x.1) = s (-x.2)
    rw [map_neg,map_neg,hx]

def baerPoint (N : ℕ) (p : U →+ A) (a : A) (u : U) (h : N • a = p u) :
    nPullback N p := ⟨(a,u),h⟩

variable (N : ℕ) (P : A) {H : PullIndex N P → Type} [∀ r, AddCommGroup (H r)]
  (π : ∀ r, H r →+ A) (φ : ∀ r, nPullback N (π r) ≃+ T)
  (q : PullIndex N P) (i : M →+ T)
  (e : killedBy N A →+ (killedBy N A →+ killedBy N M))

structure BaerComparison where
  K : killedBy N A → Type
  [grp : ∀ t, AddCommGroup (K t)]
  s : ∀ t, K t →+ A
  ψ : ∀ t, nPullback N (s t) ≃+ (A × M)
  overBase : ∀ t x, (ψ t x).1 = nPullbackPr N (s t) x
  weil : ∀ t a, (ψ t (pullbackSection N (s t) a).val).2 = (e a t).val
  F : ∀ (r : PullIndex N P) (t : killedBy N A), r.val - q.val = t.val →
    baerFibre (π q) (s t) →+ H r
  base : ∀ r t h z, π r (F r t h z) = π q z.val.1
  compat : ∀ r t h (a : A) (z : baerFibre (π q) (s t)) (ha : N • a = π q z.val.1),
    φ r (baerPoint N (π r) a (F r t h z) (ha.trans (base r t h z).symm)) =
      φ q (baerPoint N (π q) a z.val.1 ha) +
        i (ψ t (baerPoint N (s t) a z.val.2 (ha.trans z.property))).2

variable {N P π φ q i e}

theorem BaerComparison.diff (B : BaerComparison N P π φ q i e)
    (r : PullIndex N P) (t : killedBy N A) (h : r.val - q.val = t.val)
    (a : killedBy N A) :
    sectionPull N P π φ r a - sectionPull N P π φ q a = torsionProjection N i (e a t) := by
  letI := B.grp
  have ha : N • a.val = π q 0 := by rw [map_zero]; exact a.property
  have hc := B.compat r t h a.val 0 ha
  have hz : baerPoint N (π r) a.val (B.F r t h 0)
      (ha.trans (B.base r t h 0).symm) = (pullbackSection N (π r) a).val :=
    Subtype.ext (Prod.ext rfl (map_zero (B.F r t h)))
  rw [hz] at hc
  change φ r (pullbackSection N (π r) a).val =
    φ q (pullbackSection N (π q) a).val + i (B.ψ t (pullbackSection N (B.s t) a).val).2 at hc
  rw [B.weil, add_comm] at hc
  apply Subtype.ext
  exact sub_eq_iff_eq_add.mpr hc

/-- Translation of the trivializing function at a point where the
rational functions are defined and nonvanishing. -/
theorem baer_ratio {L : Type*} [Field L] (a : killedBy N A)
    (x : A) (r g : A → L) (hr : r (N • x) ≠ 0) (hg : g x ≠ 0)
    (ha : g (x + a.val) ≠ 0) :
    (r (N • (x + a.val)) / g (x + a.val)) / (r (N • x) / g x) =
      g x / g (x + a.val) := by
  have he : N • (x + a.val) = N • x := by
    rw [smul_add, show N • a.val = 0 from a.property, add_zero]
  rw [he]
  field_simp

theorem baer_weil_of_ratio {L : Type*} [Field L] {K : Type} [AddCommGroup K]
    (s : K →+ A) (ψ : nPullback N s ≃+ (A × M)) (t a : killedBy N A)
    (χ : M → L) (inj : Function.Injective χ)
    (x : A) (r g : A → L) (hr : r (N • x) ≠ 0) (hg : g x ≠ 0)
    (ha : g (x + a.val) ≠ 0)
    (triv : χ (ψ (pullbackSection N s a).val).2 =
      (r (N • (x + a.val)) / g (x + a.val)) / (r (N • x) / g x))
    (milne : g x / g (x + a.val) = χ (e a t).val) :
    (ψ (pullbackSection N s a).val).2 = (e a t).val :=
  inj (triv.trans ((baer_ratio a x r g hr hg ha).trans milne))

end Q484.Height

