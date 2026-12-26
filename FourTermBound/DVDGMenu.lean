module

public import FourTermBound.DVDGFamily
public import FourTermBound.DVDHCommon
public import FourTermBound.DVPhaseChoice

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid DI.Sample DN DN.Menu DN.Parts DQ
namespace DH
variable {I J : Box} {m n d k q M N D : ℕ} {b H r c : ℝ}
    {F : Test d k} {A : DI.Item} {P : DI.Sample.Path n m} {S : Progressions m}
    {U : Fin I.n → ℕ} {w : Pt n → ℝ}

open CX
variable {t : ℕ} {L B : ℝ} {H₀ : AddSubgroup (Vec k)}

open Signal.Selection
variable {g : Orbit n A.d A.k} {P : DI.Sample.Path n J.n}
  {K₀ : Vec t →ₗ[ℝ] Signal.Pair A.d A.k}
  {Φ : Finset (Vec n)} {θ : Pt J.n → Vec t}
  {H₁ : AddSubgroup (Vec A.k)}
  {W : Signal.Coordinates A.F H₁ J.sites b (firstCost b) (exp (-b)) t}
  {u : Pt t}

variable {R : Rule (DI.Sample.Path n J.n)}
  {T : OptionSet A J.n → DG.Series n} {hb : 100 ≤ b}

lemma complete.card (h : complete J A g w hb R T) (hd : J.n = 32) (hf : Data A.F b) :
    ((allFreq J A hb T).card:ℝ) ≤ exp (rowCost b) := by
  apply le_trans _ (list_charge hb)
  apply le_trans _ (mul_le_mul_of_nonneg_right (menu_card hb hd hf) (exp_pos _).le)
  apply (Nat.cast_le.mpr card_biUnion_le).trans
  rw [Nat.cast_sum,← nsmul_eq_mul,← sum_const]
  exact sum_le_sum (fun o ho => (h o ho).1.size)

lemma complete.discard (h : complete J A g w hb R T) (hd : J.n = 32) (hf : Data A.F b)
    (E : DI.Sample.Path n J.n → Prop) (he : exp (-(firstCost b)) ≤ R.prob E) :
    exp (-(rowCost b)) ≤ R.prob (fun P => E P ∧ usable J A g w hb T P) := by
  let bad (o : OptionSet A J.n) (P) :=
    ¬ (T o).Covers o.2 (tested A g w b o) P (exp (-(noise b)))
  let fails (P) := ∃ o ∈ choices A J hb, bad o P
  have hs : R.prob fails ≤ exp (allowance b)*exp (-(b^10000)+noise b) := by
    apply le_trans _ (mul_le_mul_of_nonneg_right (menu_card hb hd hf) (exp_pos _).le)
    rw [← nsmul_eq_mul,← sum_const]
    apply (Rule.union_bound bad (fun _ _ x => x)).trans
    exact sum_le_sum (fun o ho => (h o ho).2.bad _)
  apply le_trans _ (Rule.prob_mono (Q:=R) (P:=fun P => E P ∧ ¬ fails P)
    (fun P _ hp => ⟨hp.1,fun o ho => of_not_not fun hn => hp.2 ⟨o,ho,hn⟩⟩))
  apply le_trans _ (R.discard E fails)
  linarith only [hs,he,thrown hb]

theorem complete.partners (h : complete J A g w hb R T) (hd : J.n = 32) (ht : (t:ℝ) ≤ 2*b)
    (hw : ∀ x, |w x| ≤ 1) (hp : usable J A g w hb T P)
    (hs : Shape W g P K₀) (ha : Phase.Coordinates θ) :
    Phase.Partners (rowsAt W.test (w ∘ site P) θ) (allFreq J A hb T) (rowCost b) J θ (site P) := by
  intro u hu
  obtain ⟨o,ho,hg⟩ := probe_row hb hd ht hs hw hu
  have he := (extract_room hb).trans_le hg
  obtain ⟨ξ,hξ,hp'⟩ := (hp o ho).extract (h o ho).1 (ha.row u) (exp_pos _).le he
  refine ⟨ξ,mem_biUnion.mpr ⟨o,ho,hξ⟩,o.2,?_,hp'⟩
  exact expand_slice (option_fits (mode_budget hb)
    (whole_slice (hb.trans (mode_room hb)) J) ho) (pow_le_pow_right₀ (by linarith only [hb])
      (by decide))

end DH
end FourTerm
