import Q484.PositiveSection.ZeroGridSelectedAccept
import Q484.PositiveSection.ZeroArchCap
import Q484.PositiveSection.ZeroGridRow
import Q484.PositiveSection.ZeroShiftedCut
import Q484.PositiveSection.ZeroGridSample
import Q484.Local.PlaceSelection

open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain Finset
open Q484.Geometry Q484.Division Q484.Readout Q484.Local Q484.Main
open scoped CategoryTheory.MonObj Classical Fin.CommRing

namespace Q484.PositiveSection
set_option maxHeartbeats 3500000
set_option maxRecDepth 4096

open Q484.Smooth Q484.Arch

theorem zeroSelectedFactorsAccept {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    {A : AbelianVariety K} {E : VectorExtension A} {n N : ℕ} [NeZero N]
    {base : fieldSource K ⟶ E.total} {J : Type} [Fintype J]
    (C : RegularChart E.total base J)
    (Q : fieldRows E.total F) (label : (Fin n → ZMod N) →+ fieldRows E.total F)
    (place : Ideal (𝓞 K)) [place.IsMaximal] (p : ℕ) [Fact p.Prime]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    {g s c e₀ height Cinc : ℕ} {H₀ G : ℝ}
    (sel : gridSelection (E := E) C Q label place p g s c e₀ height Cinc H₀ G)
    {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    (hsize : Fintype.card T = s) (hg : 0 < g)
    (hTor : Fintype.card (Fin n → ZMod N) = N^(2*g))
    (hcg : Fintype.card (Option (Fin n)) * g ≤ c) {I : Type*}
    (P : I → MvPolynomial (Unit ⊕ (Option (Fin n) × J)) F)
    (d : ℕ) (H B : ℝ) (hd : ∀ j, (P j).totalDegree ≤ d)
    (hc : jointEnvelope (K := F) (fun z => ∃ j a, (P j).coeff a = z) H)
    (hA : 0 ≤ H)
    (hp : ∀ (ψ : F →+* ℂ) j m, ‖ψ ((P j).coeff m)‖ ≤ Real.exp H)
    (budget : H₀ * (1 + Real.log N) + (Fintype.card (Option (Fin n)) : ℝ) *
      ((Fintype.card T).choose (g+1) : ℝ) * G ≤ B - Real.log N)
    {D U V : Type} {l : ℕ} (order : ℕ)
    (idx : D × FullGrid (Fin n) N ≃ FullGrid (Fin n) N × ↥(jetIndices l order))
    (hidx : ∀ k i, (idx (k,i)).1 = i)
    (jet : U → FullGrid (Fin n) N → (Fin l → ℕ) → MvPolynomial V F)
    (he : ∀ x z, (∃ u j m, (jet u x j).coeff m = z) → z = 0 ∨
      ∃ j, MvPolynomial.eval (zeroTupleCoord C label x) (P j) = z)
    (degree : ℕ) (hdeg : ∀ u x j, (jet u x j).totalDegree ≤ degree)
    (Hpoint Hrecv : ℝ) (hH : 0 ≤ Hpoint)
    (hpoint : ∀ x (hx : chartKeep C 0 label x), jointEnvelope (K := F)
      (fun z => ∃ j u, sectionValue C.U (C.coord u)
        (gridBlock 0 label x j).toMul.left (hx j) = z) Hpoint)
    (r : FinitePlace F → ℝ)
    (hr : ∀ w, 0 ≤ r w)
    (rc : ∀ t : Finset (FinitePlace F), (∑ w ∈ t, r w / Module.finrank ℚ F) ≤ Hrecv)
    (q₁ : ℕ) (accept₁ : ↥(receivingPlaces F place) → FullGrid (Fin n) N → Prop)
    (hq₁ : 0 < q₁)
    (ht₁ : 3 * ((((receivingPlaces F place).card + Fintype.card (InfinitePlace F)) *
      Fintype.card (FullGrid (Fin n) N)) * s.choose c) < q₁^c)
    (ha₁ : ∀ w x, (univ.filter fun a : Option (Fin n) → Fin n → ZMod N =>
      ¬ accept₁ w (x + gridTorsionEmbed (Fin n) N a)).card * q₁ ≤
        Fintype.card (Option (Fin n) → Fin n → ZMod N))
    (receive : ∀ (v : ↥(receivingPlaces F place)) x, accept₁ v x → ∀ u, ∀ j ∈ jetIndices l order, ∀ m,
          v.val ((jet u x j).coeff m) ≤ Real.exp (r v.val)) :
    let raw := fun u => shiftedJet (jetIndices l order) idx 1 (jet u)
    let L := Real.log (((d : ℝ)+1)^Fintype.card (Unit ⊕ (Option (Fin n) × J)))
    ∃ (S : Finset (FullGrid (Fin n) N))
      (good : FinitePlace F → FullGrid (Fin n) N → Prop)
      (arch : InfinitePlace F → FullGrid (Fin n) N → Prop)
      (b : FinitePlace F → ℝ) (aa : InfinitePlace F → ℝ),
      S.Nonempty ∧ S.card = Fintype.card T ∧
      (∀ v x, (S.filter fun y => ¬ good v (x+y)).card ≤ c) ∧
      (∀ w x, (S.filter fun y => ¬ arch w (x+y)).card ≤ c) ∧
      (∀ x, jointEnvelope (K := F) (fun z => ∃ u k t m, (raw u (k,x) (t,x)).coeff m = z)
        (H + (Hpoint + Real.log N)*d + L)) ∧
      (∀ u (i j : D × FullGrid (Fin n) N), i.2 ≠ j.2 → raw u i j = 0) ∧
      (∀ (v : FinitePlace F) u m x, good v x → ∀ k t, v ((raw u (k,x) (t,x)).coeff m) ≤ (2:ℝ)^b v) ∧
      (∀ (w : InfinitePlace F) u m x, arch w x → ∀ k t,
        ‖w.embedding ((raw u (k,x) (t,x)).coeff m)‖ ≤ (2:ℝ)^aa w) ∧
      (∀ u i j, (raw u i j).totalDegree ≤ degree) ∧
      (∀ v, 0 ≤ b v) ∧ (∀ w, 0 ≤ aa w) ∧
      (∀ t, coefficientCost t b aa ≤ (H + (B + height*Real.log N)*d + L + Hrecv) / Real.log 2) ∧
      (∀ w, aa w ≤ (H + height*Real.log N*d + L) / Real.log 2) ∧
      ∀ v ∈ receivingPlaces F place, b v = r v / Real.log 2 := by
  intro raw L
  let family := fun x z => ∃ u j m, (jet u x j).coeff m = z
  obtain ⟨S,good,arch,a,f,hs,hcard,hf,ha,ha₀,hf₀,cost,av,fv,hheight,hrecv⟩ :=
    zeroGridSelectedAccept C Q label place p sel hsize hg hTor hcg P d H B hd hc budget family q₁ accept₁ hq₁ ht₁ ha₁ he
  have rv := fun (v : ↥(receivingPlaces F place)) x (hx : good v.val x) => receive v x (hrecv v x hx)
  have hrow := zeroGridRow C label P d H hd hc family he hH hpoint
  let M := H + height*Real.log N*d + L
  have hn : (1:ℝ) ≤ N := by exact_mod_cast NeZero.pos N
  have hlog := Real.log_nonneg hn
  have hpos : 0 ≤ M := by
    have hL : 0 ≤ L := Real.log_nonneg (one_le_pow₀ (by simp))
    unfold M
    positivity
  have hu (w : InfinitePlace F) x (hx : arch w x) z (hz : family x z) :
      ‖w.embedding z‖ ≤ Real.exp (min (a w) M) := by
    rw [Real.exp_strictMono.monotone.map_min]
    refine le_min (av w x hx z hz) ?_
    refine zeroArchCap P d H (height*Real.log N) hd hp hA (by positivity)
      w (zeroTupleCoord C label x) ?_ z (he x z hz)
    intro j
    rw [Real.exp_nat_mul, Real.exp_log (zero_lt_one.trans_le hn)]
    exact (zeroTupleCoordArch C label x w.embedding j).trans (hheight w x hx)
  let f₀ := fun v => if v ∈ receivingPlaces F place then 0 else f v
  have hf' (v) : 0 ≤ f₀ v := by unfold f₀; split <;> first | exact le_rfl | exact hf₀ v
  have cc (t) : coefficientCost t f₀ (fun w => min (a w) M) ≤ H + (B + height*Real.log N)*d + L := by
    refine le_trans (zeroCostMin f₀ a M t) (le_trans ?_ (cost t))
    unfold coefficientCost
    refine add_le_add (Finset.sum_le_sum ?_) le_rfl
    intro v _
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    unfold f₀
    split
    · exact hf₀ v
    · exact le_rfl
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈⟩ := zeroShiftedCut order idx hidx jet _ _ Hrecv
    (receivingPlaces F place) f₀ r (fun w => min (a w) M) good arch degree hrow hf' hr
    (fun w => le_min (ha₀ w) hpos) cc (fun t => by simpa [coefficientCost] using rc t)
    (fun v hv => by simpa only [f₀, if_neg hv] using fv v hv) (fun v hv => rv ⟨v,hv⟩) hu hdeg
  exact ⟨S,good,arch,fun v => (f₀ v + r v) / Real.log 2,fun w => min (a w) M / Real.log 2,
    hs,hcard,hf,ha,h₁,h₂,h₃,h₄,h₅,h₆,h₇,h₈,fun w =>
      div_le_div_of_nonneg_right (min_le_right _ _) (Real.log_nonneg (by norm_num)),fun v hv => by simp [f₀,hv]⟩

#print axioms zeroSelectedFactorsAccept
end Q484.PositiveSection





