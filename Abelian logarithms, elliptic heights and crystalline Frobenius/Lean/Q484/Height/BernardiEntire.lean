import Q484.Signed.SigmaPointValue
import Q484.Signed.SigmaSubstValue

namespace Q484.Height
open PowerSeries Q484.Signed

def BernardiEntireIdentity (f d : ℂ → ℂ) (z v q : ℂ) : Prop :=
  f (z+v) * f (z+q) * f (v+q) + d (z+v+q) * f z * f v * f q =
    f (z+v+q) * d z * f v * f q + f (z+v+q) * f z * d v * f q +
    f (z+v+q) * f z * f v * d q

theorem bernardi_entire_identity (f d : ℂ → ℂ) (hf : Continuous f) (hd : Continuous d)
    (S : Set (ℂ × ℂ × ℂ)) (dense : Dense S)
    (nz : ∀ a ∈ S, f (a.1+a.2.1+a.2.2) ≠ 0 ∧ f a.1 ≠ 0 ∧ f a.2.1 ≠ 0 ∧ f a.2.2 ≠ 0)
    (fw : ∀ a ∈ S, f (a.1+a.2.1) * f (a.1+a.2.2) * f (a.2.1+a.2.2) /
      (f (a.1+a.2.1+a.2.2)*f a.1*f a.2.1*f a.2.2) =
      d a.1/f a.1 + d a.2.1/f a.2.1 + d a.2.2/f a.2.2 -
        d (a.1+a.2.1+a.2.2)/f (a.1+a.2.1+a.2.2))
    (z v q : ℂ) : BernardiEntireIdentity f d z v q := by
  have cl : IsClosed {a : ℂ × ℂ × ℂ | BernardiEntireIdentity f d a.1 a.2.1 a.2.2} := by
    unfold BernardiEntireIdentity
    apply isClosed_eq <;> fun_prop
  apply (show (z,v,q) ∈ {a : ℂ × ℂ × ℂ | BernardiEntireIdentity f d a.1 a.2.1 a.2.2} from ?_)
  refine closure_minimal ?_ cl (dense (z,v,q))
  intro a ha
  obtain ⟨h₀,h₁,h₂,h₃⟩ := nz a ha
  have eq := fw a ha
  field_simp at eq
  change BernardiEntireIdentity f d a.1 a.2.1 a.2.2
  unfold BernardiEntireIdentity
  linear_combination eq

theorem bernardi_entire_rescale_value {f : PowerSeries ℂ} {a x y : ℂ}
    (h : SeriesValue (a*x) f y) : SeriesValue x (rescale a f) y := by
  rw [rescale_eq_subst, PowerSeries.smul_eq_C_mul]
  exact h.subst_linear

theorem bernardi_entire_line (F : PowerSeries ℂ) (f d : ℂ → ℂ)
    (hf : ∀ z, SeriesValue z F (f z)) (hd : ∀ z, SeriesValue z (derivative F) (d z))
    (fw : ∀ z v q, BernardiEntireIdentity f d z v q)
    (u v s x : ℂ) :
    ∃ y, SeriesValue x
      (rescale s F * rescale (u+v) F * rescale (s+(v-u)) F +
        rescale (s+v) (derivative F) * rescale u F * rescale (s+ -u) F * rescale v F) y ∧
      SeriesValue x
      (rescale (s+v) F * rescale u (derivative F) * rescale (s+ -u) F * rescale v F +
       rescale (s+v) F * rescale u F * rescale (s+ -u) (derivative F) * rescale v F +
       rescale (s+v) F * rescale u F * rescale (s+ -u) F * rescale v (derivative F)) y := by
  have h (a : ℂ) := bernardi_entire_rescale_value (hf (a*x))
  have k (a : ℂ) := bernardi_entire_rescale_value (hd (a*x))
  have eq := fw (u*x) ((s+ -u)*x) (v*x)
  unfold BernardiEntireIdentity at eq
  rw [show u*x+(s+ -u)*x = s*x by ring,← add_mul,← add_mul,← add_mul,
    show s+ -u+v = s+(v-u) by ring] at eq
  refine ⟨_,(((h s).mul (h (u+v))).mul (h (s+(v-u)))).add
    ((((k (s+v)).mul (h u)).mul (h (s+ -u))).mul (h v)),?_⟩
  rw [eq]
  exact (((((h (s+v)).mul (k u)).mul (h (s+ -u))).mul (h v)).add
    ((((h (s+v)).mul (h u)).mul (k (s+ -u))).mul (h v))).add
    ((((h (s+v)).mul (h u)).mul (h (s+ -u))).mul (k v))

end Q484.Height
