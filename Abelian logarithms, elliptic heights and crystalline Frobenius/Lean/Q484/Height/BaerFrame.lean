import Q484.Height.TrivializationRatio

namespace Q484.Height

variable {A T L : Type} [AddCommGroup A] [AddCommGroup T] [Field L]
  (N : ℕ) (P : A) {H : PullIndex N P → Type} [∀ r, AddCommGroup (H r)]
  (π : ∀ r, H r →+ A) (φ : ∀ r, nPullback N (π r) ≃+ T)
  (q : PullIndex N P) (i : Additive Lˣ →+ T)
  (e : killedBy N A →+ (killedBy N A →+ killedBy N (Additive Lˣ)))

/-- The frame is evaluated away from its divisor at both points.
The Milne ratio uses the point -t for the inverse frame. -/
structure BaerFrame where
  K : killedBy N A → Type
  [grp : ∀ t, AddCommGroup (K t)]
  s : ∀ t, K t →+ A
  ψ : ∀ t, nPullback N (s t) ≃+ (A × Additive Lˣ)
  overBase : ∀ t x, (ψ t x).1 = nPullbackPr N (s t) x
  frame : ∀ t a, ∃ (x : nPullback N (s t)) (g : A → Lˣ) (c : Lˣ),
    (ψ t x).2.toMul = c * g x.val.1 ∧
    (ψ t (x + (pullbackSection N (s t) a).val)).2.toMul = c * g (x.val.1 + a.val) ∧
    (e a (-t)).val.toMul = g x.val.1 / g (x.val.1 + a.val)
  F : ∀ (r : PullIndex N P) (t : killedBy N A), r.val - q.val = t.val →
    baerFibre (π q) (s t) →+ H r
  base : ∀ r t h z, π r (F r t h z) = π q z.val.1
  compat : ∀ r t h (a : A) (z : baerFibre (π q) (s t)) (ha : N • a = π q z.val.1),
    φ r (baerPoint N (π r) a (F r t h z) (ha.trans (base r t h z).symm)) =
      φ q (baerPoint N (π q) a z.val.1 ha) +
        i (ψ t (baerPoint N (s t) a z.val.2 (ha.trans z.property))).2

variable {N P π φ q i e}

def BaerFrame.toComparison (B : BaerFrame N P π φ q i e) :
    BaerComparison N P π φ q i e where
  K := B.K
  grp := B.grp
  s := B.s
  ψ := B.ψ
  overBase := B.overBase
  weil := by
    letI := B.grp
    intro t a
    obtain ⟨x,g,c,hx,ha,hm⟩ := B.frame t a
    have h := inverse_frame_ratio N (B.s t) (B.ψ t) a x g c hx ha (e a (-t)) hm
    rw [map_neg] at h
    exact h.trans (neg_neg (e a t).val)
  F := B.F
  base := B.base
  compat := B.compat

end Q484.Height