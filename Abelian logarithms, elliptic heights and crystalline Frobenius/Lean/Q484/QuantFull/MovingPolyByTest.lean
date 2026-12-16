import Q484.QuantFull.MovingPoly
import Q484.QuantFull.ThetaRawDef
namespace Q484.QuantTheta
open Q484.CompareFull Q484.Main
open Q484.TraceNext Q484.OnePlaceFull
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 16384


open NumberField

open Q484.Stopping

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 30000000
open Q484.PositiveSection

variable {ι L₀ : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField L₀] [CharZero L₀] [IsUltrametricDist L₀] {r t : ℕ} {E : ℝ} {x₀ : ι → L₀}


omit [Fintype ι] [Nonempty ι] in
private theorem zeroOrOne {K : Type} [Field K] {k : ℕ}
    (j : Fin k → Letter ι) :
    pureCoordinates k (jetDirection ι K) j = 0 ∨ pureCoordinates k (jetDirection ι K) j = 1 := by
  unfold pureCoordinates
  by_cases h : ∃ i, jetDirection ι K (j i) = 0
  · obtain ⟨i,hi⟩ := h
    exact Or.inl (Finset.prod_eq_zero (Finset.mem_univ i) hi)
  right
  apply Finset.prod_eq_one
  intro i _
  have hn : jetDirection ι K (j i) ≠ 0 := fun hi => h ⟨i,hi⟩
  generalize j i = v at hn ⊢
  rcases v with (_ | a | ab)
  · rfl
  · exact False.elim (hn rfl)
  · change (1 : Matrix ι ι K) ab.1 ab.2 ≠ 0 at hn
    change (1 : Matrix ι ι K) ab.1 ab.2 = 1
    by_cases he : ab.1 = ab.2 <;> simp [Matrix.one_apply,he] at *

theorem movingPolyByTest {seq : QuantitativeInput r t E x₀}
    (hs : seq.SmallValue) (hr : 0 < r)
    {A₁ C₁ γ lam : ℝ} {b : ℕ} (hA : 1 ≤ A₁) (hb : 1 ≤ b) (hC : ScaleBound b t C₁)
    (hγ : 0 < γ) (hγ' : γ < 1) (hl : 0 < lam)
    {stage M aux : ℕ → ℕ} {τ : ℂ} {U₀ : Matrix ι ι ℂ} {v₀ : ι → ℂ} {p : ℕ}
    (stop : Stopped seq A₁ C₁ τ U₀ v₀ p stage aux M)
    (L : Type) [Field L] [NumberField L] [Algebra L ℂ] {d : ℕ} (ιe : Fin d ≃ Letter ι)
    (hk : 2 ≤ Fintype.card ι * r) (hdim : 0 < d) [Fact p.Prime]
    {e₁ power : ℕ} {E₀ z K₀ C₀ accuracy : ℝ}
    (a bound : ℕ) (u T A C : ℝ) (hu : 45 ≤ u) (huz : u+3 ≤ z) {b₀ cGrid : ℝ} :
    let k := Fintype.card ι * r
    let D := fun i => ((⌈stageD γ lam (seq.powerStage A₁ i (stage i))⌉₊:ℕ):ℝ)
    ∀ᶠ i in atTop, ∀ test,
    Q484.QuantTheta.RawGrid seq.θ L M D k d p e₁ power E₀ z K₀ C₀ accuracy
      (Fintype.card ι) b₀ cGrid a (u+1) T A C i test →
    MovingPoly seq L M D d p e₁ power ιe E₀ z K₀ C₀ accuracy bound b₀ cGrid a u T A C i test := by
  intro k D
  obtain ⟨scale,recv⟩ := hs.receiver hr hA hb hC hγ hγ' hl stop.range
  have hk' : 0 < k := by unfold k; omega
  filter_upwards [modelFinite (p:=p) scale hk hdim (show 0 < (1:ℕ) by decide) hu huz,
    movingModelTrue hs hr hA hb hC hγ hγ' hl stop L ιe hk hdim,
    singleBudget scale hk hdim (show 0 < (1:ℕ) by decide) A u hu,
    gridJetBudget seq bound scale hk hdim (z-1) (by linarith),
    recv 1 (by norm_num), scale.D_top.eventually (eventually_ge_atTop 1)]
    with i finite receive orig sample hheight hd test est
  unfold MovingPoly
  intro k' m N β R J₀ J slots P₁ full W₀ nz nb G K _ _ _ _ _ _ _
    σ₀ S hindex q hq χ hχ hqmul hχmul idx U V hDM h₀ hsampled ζ hζ hroot
    B hB hB' hU hV left bad hbad hleft S' P T₁ right single
    den hne hlog hden hsize I scale' radius sz d₁ hfield fw places hnePlaces
    hs₁ Kv _ embed hdense _ prime hprime compat hn0 hover hnorm hint hunit w hw₀ hweight₀
    poly hbudget grid hinj hgrid hdegree degree point lift isom hp hZ he tensor tens h₁ left₁ hsample node
  have hd₀ : ∀ j, ((1:ℕ):K)*h₀ j ∈ (integralClosure ℤ K).toSubring := by
    intro j
    rcases zeroOrOne (K:=K) (wordEquiv k' ιe j) with h|h <;> simp [h₀,h]
  have ha₀ : ∀ ψ : K →+* ℂ, ∀ j, ‖ψ (h₀ j)‖ ≤ 1 := by
    intro ψ j
    rcases zeroOrOne (K:=K) (wordEquiv k' ιe j) with h|h <;> simp [h₀,h]
  obtain ⟨hv,hdv,hall⟩ := movingHeight β σ₀.toRingHom h₀ (fun j => σ₀ (h₀ j)) (fun _ => rfl)
    le_rfl hd₀ ha₀
  have hlocal := finite S' q hq χ hχ ζ hroot (movingDirection β h₀) zero_le_one
    hdv hall left places Kv embed hover hnorm hint hunit hZ
  obtain ⟨D₀,hne₀,hlog₀,hden₀,hsize₀⟩ := orig S' q hq χ hχ ζ hroot
    (movingDirection β h₀) zero_le_one (hB.trans hB') hdv hall left den hne hlog hden hsize
  have hD : 1 ≤ D i := by unfold D; exact_mod_cast hd
  have ht := seq.ht
  have hscale : (m:ℝ) ≤ scale' := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow hD (by unfold exponent; positivity))
  have hindex' : S'.index = m := (congrArg AddSubgroup.index (principalRowMap S)).trans hindex
  let replacement := fun v => modelReplacement P full m J J₀ (poly v) tens χ ζ q
  refine est σ₀ S hindex q hq χ hχ hqmul hχmul idx U V hDM (fun j => σ₀ (h₀ j)) hsampled ζ hζ hroot
    (movingDirection β h₀) hv hB hB' zero_le_one (hB.trans hB') hU hV hdv hall left hbad hleft
    D₀ hne₀ hlog₀ hden₀ hsize₀ ι d₁ hfield rfl fw places hnePlaces hs₁ Kv embed hdense prime hprime
    compat hn0 hover hnorm hint hunit w hw₀ hweight₀ replacement grid hinj
    hdegree ?_ point hlocal ?_ ?_ tensor ?_
  · intro v hv₁
    exact modelReplacement_degree P full m J J₀ (poly v) tens χ ζ q (degree v hv₁)
      (gridJets_map_degree L K seq i ιe) hbudget
  · intro v
    exact receive q hq χ ζ hχ hroot places Kv embed hover hnorm hint hunit v (point v)
      (lift v) (isom v) (hp v) P left (poly v.val) (he v)
  · intro v hv₁ i₁
    obtain ⟨D₁,hne₁,hlog₁,hden₁,hsize₁⟩ := hsample v hv₁ i₁
    obtain ⟨D₂,hne₂,hlog₂,hden₂,hsize₂⟩ := sample i hheight.1 ιe (fun j => grid v j (i₁ j))
      (fun j => hgrid v hv₁ j _) L σ₀.toRingHom S' q hq χ hχ ζ hroot (left₁ v i₁)
      scale' hscale D₁ hne₁ hlog₁ hden₁ hsize₁
    rw [sub_add_cancel] at hlog₂ hsize₂
    refine ⟨D₂,hne₂,hlog₂,?_,?_⟩
    · intro l a b
      dsimp only [replacement]
      rw [modelReplacement_eval]
      exact hden₂ l a b
    · intro φ l a b
      dsimp only [replacement]
      rw [modelReplacement_eval]
      exact hsize₂ l φ.toRingHom a b
  · intro v hv₁ i₁ φ
    obtain ⟨g,U',model,htest⟩ := node v hv₁ i₁ φ
    exact ⟨g,U',model.localizedTheta (θ:=seq.θ) (D:=D i) (zero_le_one.trans hD) hk'
      S' hindex' idx hq hχ _ (modelReplacement_eval P full m J J₀ (poly v) tens χ ζ q
        (fun j => (grid v j (i₁ j) : K))),htest⟩

#print axioms movingPolyByTest
end Q484.QuantTheta


