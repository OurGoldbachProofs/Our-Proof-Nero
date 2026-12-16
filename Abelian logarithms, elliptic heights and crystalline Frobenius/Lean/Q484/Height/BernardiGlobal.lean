import Q484.Height.BernardiRegular
import Q484.Height.BernardiExtend
import Q484.Height.BernardiOpen

namespace Q484.Height
open PowerSeries Q484.Signed WeierstrassCurve.Affine

local instance bernardiGlobalPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩

/-- Extend from a common open subgroup and compare every admissible
positive multiple in that subgroup. -/
theorem bernardi_global {K G : Type*} [NormedField K] [CharZero K] [CompleteSpace K]
    [AddCommGroup G] [AddGroup.FG G]
    (W : WeierstrassCurve.Affine ℤ) (f : G →+ (W.map (Int.castRingHom ℚ)).Point)
    (hf : Function.Injective f) (x y : G → ℚ)
    (hxy : ∀ A, A ≠ 0 → ∃ h : (W.map (Int.castRingHom ℚ)).Nonsingular (x A) (y A),
      f A = Point.some _ _ h)
    (bad : Finset Nat.Primes)
    (good : ∀ p : Nat.Primes, p ∉ bad → (W.map (Int.castRingHom (ZMod p.val))).IsElliptic)
    (disc : G → Prop)
    (E : Option (↥bad) → Type*) [∀ p, AddCommGroup (E p)]
    [∀ p, TopologicalSpace (E p)] [∀ p, IsTopologicalAddGroup (E p)]
    [∀ p, CompactSpace (E p)]
    (loc : ∀ p, G →+ E p) (U : ∀ p, AddSubgroup (E p))
    (hop : ∀ p, IsOpen (U p : Set (E p)))
    (small : ∀ A, loc none A ∈ U none → disc A)
    (pole : ∀ p : ↥bad, ∀ A, A ≠ 0 → loc (some p) A ∈ U (some p) →
      bernardiVal p.val.val (x A) < 0)
    (L : K → K) (mulL : ∀ a b, a ≠ 0 → b ≠ 0 → L (a*b) = L a + L b)
    (z : G →+ K) (σ : G → K) (P : PowerSeries K) (even : sigmaEven P)
    (hz : ∀ A, disc A → A ≠ 0 → z A ≠ 0) (hs : ∀ A, disc A → A ≠ 0 → σ A ≠ 0)
    (values : ∀ A, disc A → A ≠ 0 → SeriesValue (z A) (bernardiSeries P) (σ A))
    (coords : ∀ A, disc A → A ≠ 0 → SeriesValue (z A) (1+X^2*P) ((z A)^2*(x A : K)))
    {F : Type*} [Field F] (ι : K →+* F)
    (fw : ∀ a b : F, ReciprocalFactor
      (PowerSeries.map ι (bernardiSeries (P+C ((W.b₂ : K)/12)))) a b) :
    ∃ (m : ℕ) (h : G → K), 0 < m ∧
      (∀ A B, h (A+B) + h (A-B) = 2*h A + 2*h B) ∧
      (∀ A B, heightPolar h A B = heightPolar h B A) ∧
      (∀ A B D, heightPolar h (A+B) D = heightPolar h A D + heightPolar h B D) ∧
      (∀ A B D, heightPolar h A (B+D) = heightPolar h A B + heightPolar h A D) ∧
      (∀ A, heightPolar h A A = h A) ∧
      (∀ A, h A = bernardiHeight L x σ (m • A) / (m : K)^2) ∧
      (∀ A (n : ℕ), n ≠ 0 → n • A ∈ (nsmulAddMonoidHom (α := G) m).range →
        h A = bernardiHeight L x σ (n • A) / (n : K)^2) := by
  obtain ⟨m,hm,tf,hd,hp⟩ := bernardi_open bad x disc E loc U hop small pole
  let S := (nsmulAddMonoidHom (α := G) m).range
  letI : Module.IsTorsionFree ℤ S := tf
  have nz (A : S) (ha : A ≠ 0) : (A : G) ≠ 0 := fun e => ha (Subtype.ext e)
  have quad := bernardi_regular W (f.comp S.subtype) (fun _ _ h => Subtype.ext (hf h))
    (fun A => x A) (fun A => y A) (fun A ha => hxy A (nz A ha)) (↑bad)
    good (fun p h A ha => hp p h A A.property (nz A ha)) L mulL
    (z.comp S.subtype) (fun A => σ A) P even
    (fun A ha => hz A (hd A A.property) (nz A ha))
    (fun A ha => hs A (hd A A.property) (nz A ha))
    (fun A ha => values A (hd A A.property) (nz A ha))
    (fun A ha => coords A (hd A A.property) (nz A ha)) ι fw
  let b := bernardiHeight L (fun A : S => x A) (fun A : S => σ A)
  have eb (A : S) : b A = bernardiHeight L x σ (A : G) := by
    by_cases ha : A = 0
    · simp [ha,b,bernardiHeight]
    · simp [ha,nz A ha,b,bernardiHeight]
  let d : G →+ S := (nsmulAddMonoidHom (α := G) m).rangeRestrict
  have he (A : G) (n : ℕ) (hn : n ≠ 0) (hA : n • A ∈ S) :
      bernardiExtend b d m A = bernardiHeight L x σ (n • A) / (n : K)^2 := by
    rw [bernardiExtend_nat_eq S b d m quad (fun _ => rfl) hm.ne' A n hn hA,eb]
  have qu := bernardiExtend_quadratic b d m quad
  have h0 : bernardiExtend b d m 0 = 0 := by simp [bernardiExtend,b,bernardiHeight]
  obtain ⟨sym,first,second,diag⟩ := heightPolar_bilinear _ h0 qu
  exact ⟨m,bernardiExtend b d m,hm,qu,sym,first,second,diag,
    fun A => he A m hm.ne' (d A).property,he⟩

end Q484.Height
