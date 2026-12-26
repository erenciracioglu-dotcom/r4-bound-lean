module

public import FourTermBound.DVMask

@[expose] public section

noncomputable section
namespace FourTerm
open Real Finset
open scoped Classical
set_option maxHeartbeats 800000
set_option maxRecDepth 16384

open Grid Local
namespace Smoothing
variable {α : Type} {n d a k : ℕ} {x v g : ℝ}

def separatedTerm (W : Vec n → Vec d → ℝ) (D : Fin k → Vec d) (H : Fin a → Pt d)
    (S : Vec a) (B : Sample α a k) (m : ℕ) (t : Pt d) (x v : ℝ)
    (b : Vec d) (y : Vec n) (z : Vec k) (c : ℝ) : ℝ :=
  before (block b v) (Matches m (integers b) t) (W y (arg b v)) c
    (profile B (massFactor S) (linear H (integers b)) (z + action D (integers b)))
    (allowance x) (reserve x)

/-- The score in DU (3) after both spatial cuts and the replacement (4).
The chart penalty is charged even at residues not selected by the old mask. -/
def SeparatedScore (J : Box) (f : Pt J.n → ℝ) (g : ℝ) (P : Fin d → Quad J.n)
    (Z : Fin k → Quad J.n) (Y : Pt J.n → Vec n)
    (W : Vec n → Vec d → ℝ) (D : Fin k → Vec d) (H : Fin a → Pt d)
    (S : Vec a) (B : Sample α a k) (m : ℕ) (t : Pt d) (x v : ℝ) : Prop :=
  0 < ∑ i ∈ J.sites, separatedTerm W D H S B m t x v
    (value P i) (Y i) (value Z i) (f i-g)

def Coordinates (J : Box) (P : Fin d → Quad J.n) (H : Fin a → Pt d)
    (S : Vec a) (E : Fin a → Vec d → ℝ) (v : ℝ) : Prop :=
  ∀ i ∈ J.sites, block (value P i) v →
    ∀ j, E j (arg (value P i) v) = linear H (integers (value P i)) j / S j

lemma combine_term (W : Vec n → Vec d → ℝ) (D : Fin k → Vec d) (H : Fin a → Pt d)
    (S : Vec a) (B : Sample α a k) (m q : ℕ) (t : Pt d) (v r μ : ℝ)
    (b : Vec d) (y : Vec n) (z : Vec k) (c : ℝ) (u : α)
    (E : Fin a → Vec d → ℝ) (A : Fin k → Vec a)
    (h : block b v → ∀ j, E j (arg b v) = linear H (integers b) j / S j) :
    after (block b v) (Matches m (integers b) t) (W y (arg b v)) c
      (summand B S r q A (linear H (integers b)) (z + action D (integers b)) u) μ =
    if block b v then
      (if Matches m (integers b) t ∧ Matches q (B.P u) (linear H (integers b)) then
        c * liftedWeight ((spread W D (B.φ u) H S E (B.P u) A r).atY y) v b z else 0)
      - μ else 0 := by
  by_cases hb : block b v
  · have he : kernel S r E (B.P u) (arg b v) = mask S r (B.P u - linear H (integers b)) := by
      simp only [kernel,mask,h hb,Pi.sub_apply,Int.cast_sub,sub_div]
    have he' : liftedWeight ((spread W D (B.φ u) H S E (B.P u) A r).atY y) v b z =
        W y (arg b v) * mask S r (B.P u - linear H (integers b)) *
         B.φ u ((z + action D (integers b)) + action A (B.P u - linear H (integers b))) := by
      rw [adjust_lift,← he]
      rfl
    rw [after,summand,he',ite_eq_left hb,ite_eq_left hb]
    by_cases hm : Matches m (integers b) t <;>
      by_cases hq : Matches q (B.P u) (linear H (integers b)) <;> simp [hm,hq]; ring
  · simp [after,hb]

variable {J : Box} {f : Pt J.n → ℝ} {P : Fin d → Quad J.n} {Z : Fin k → Quad J.n}
    {Y : Pt J.n → Vec n} {W : Vec n → Vec d → ℝ} {D : Fin k → Vec d} {H : Fin a → Pt d}
    {S : Vec a} {B : Sample α a k} {m q : ℕ} {t : Pt d} {E : Fin a → Vec d → ℝ} {A : Fin k → Vec a}

theorem extract (h : SeparatedScore J f g P Z Y W D H S B m t x v)
    (hx : 100 ≤ x) (ha : (a:ℝ) ≤ x)
    (hf : ∀ i ∈ J.sites, 0 ≤ f i ∧ f i ≤ 1) (hg : 0 ≤ g ∧ g ≤ 1)
    (hs : ∀ j, 0 < S j) (hw : MaskBounds W (earlyLip x))
    (hm : 0 < m) (hm' : log m ≤ x^250)
    (he : Coordinates J P H S E v) (hel : ∀ j, Lip (E j) (earlyLip x))
    (hφ : ∀ u ∈ B.sites, TestBounds (B.φ u) (earlyLip x))
    (hq : 0 < q) (hq' : log q ≤ djBudget x ^ 150)
    (hadj : ShiftEstimate B (massFactor S) S (shiftWidth x) q A (shiftError x)) :
    ∃ (V : Spatial n d k) (l : ℕ) (t' : Pt d),
      0 < l ∧ log l ≤ residueCost x ∧ SpatialRegular V (localLip x) ∧
      SpatialScore J f g P Z V Y l t' v (2*localMargin x) := by
  let b (i : Pt J.n) := value P i
  let z (i : Pt J.n) := value Z i
  let c (i : Pt J.n) := f i - g
  have hc : ∀ i ∈ J.sites, |c i| ≤ 1 := by
    intro i hi
    unfold c
    rw [abs_le]
    constructor <;> linarith only [(hf i hi).1,(hf i hi).2,hg.1,hg.2]
  obtain ⟨u,hu,hu'⟩ := choose_sample hs (exp_pos _) hq hadj (shift_le hx)
    (reserve_big hx hs ha hq hq') J.sites (fun i => block (b i) v)
    (fun i => Matches m (integers (b i)) t) (fun i => W (Y i) (arg (b i) v)) c
    (fun i => linear H (integers (b i))) (fun i => z i + action D (integers (b i)))
    (fun i _ => (hw.cap _ _).1) hc h
  let V := spread W D (B.φ u) H S E (B.P u) A (shiftWidth x)
  let gate (i : Pt J.n) := Matches m (integers (b i)) t ∧ Matches q (B.P u) (linear H (integers (b i)))
  let key (i : Pt J.n) := rems (m*q) (integers (b i))
  let F (i : Pt J.n) := c i * liftedWeight (V.atY (Y i)) v (b i) (z i)
  have score : 0 < ∑ i ∈ J.sites, if block (b i) v then
      (if gate i then F i else 0) - 2*localMargin x else 0 := by
    apply lt_of_lt_of_eq hu'
    refine sum_congr rfl fun i hi => ?_
    exact combine_term W D H S B m q t v (shiftWidth x) _ (b i) (Y i) (z i) (c i) u E A (he i hi)
  have refines : ∀ i j, key i = key j → (gate i ↔ gate j) :=
    fun _ _ => split_matches _ _ _ _ _
  have score' : 0 < ∑ i ∈ J.sites, if block (b i) v then
      (@ite ℝ (gate i) (Classical.propDecidable _) (F i) 0) - 2*localMargin x else 0 := by
    apply lt_of_lt_of_eq score
    refine sum_congr rfl fun i _ => ?_
    by_cases j : gate i <;> simp only [j,ite_true,ite_false]
  obtain ⟨i,_,_,hi⟩ := choose_key J.sites (fun j => block (b j) v) gate F key refines
    (show 0 ≤ 2*localMargin x by unfold localMargin; positivity) score'
  refine ⟨V,m*q,integers (b i),Nat.mul_pos hm hq,combined_residue hx hm hq hm' hq',
    spread_regular hx ha hw (hφ u hu) hel _ _ _ _ _,?_⟩
  unfold SpatialScore
  simp only [sheet_residue]
  apply lt_of_lt_of_eq hi
  refine sum_congr rfl fun j _ => ?_
  dsimp only [F,key,c,b,z]
  by_cases he : block (value P j) v ∧ rems (m*q) (integers (value P j)) = rems (m*q) (integers (value P i))
  · rw [ite_eq_left he, ite_eq_left he]
  · rw [ite_eq_right he, ite_eq_right he]

end Smoothing
end FourTerm
