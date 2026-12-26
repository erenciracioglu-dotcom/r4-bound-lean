module

public import FourTermBound.DVDADenseStep

@[expose] public section

noncomputable section
namespace FourTerm.DA
open Finset Real ShiftRoth ShiftRoth.Pair ShiftRoth.Pair.Optimize.Levels
open scoped Classical
set_option exponentiation.threshold 4096
set_option maxHeartbeats 800000
set_option maxRecDepth 16384
variable {G : Type} [Fintype G] [AddCommGroup G]
  {Γ Λ : Finset (CharG G)} {a b L r t u α s v : ℝ} {E A C X Y : Finset G}

lemma Track.advance (h : Track X E Γ L a t r) (sc : Scale L a) (hs : 1 ≤ s)
    (hv : Reg Λ v) (card : size Λ ≤ size Γ + increment L*s)
    (cost : Paid r v (20000*s*log a)) (x : G)
    (gain : exp (s/100000)*required L t ≤ freq E (ball Λ v) x) :
    Track X (slice E (ball Λ v) x) Λ L a (t+s) v := by
  refine ⟨⟨by linarith only [hs,h.nonneg],slice_sub _ _ _,hv,?_,?_,?_,
    (slice_triples _ _ _).trans h.tri⟩,fun z hz => h.lift _ (four_slice _ _ _ z hz)⟩
  · linarith only [h.rank,card]
  · exact (h.rad.trans cost).relax hv.pos.le (by
      linarith only [mul_le_mul_of_nonneg_right hs sc.log_nn,sc.log_nn])
  rw [show required L (t+s) = exp (s/100000)*required L t by
    unfold required
    rw [show -L+(t+s)/100000 = s/100000+(-L+t/100000) by ring,exp_add]
    ring]
  exact gain

lemma Track.next (h : Track X E Γ L a t r) (sc : Scale L a) (ha : 10^450 ≤ a)
    (fail : ¬ContainsBall X L a) : ∃ F Λ z v, t+1 ≤ z ∧ Track X F Λ L a z v := by
  have rk := Optimize.Levels.rank_ok sc ha h.cap h.rank
  obtain ⟨u,hu⟩ := narrow (Moving.wider sc) rk h.reg
  obtain ⟨v,hv⟩ := narrow (Moving.wider sc) rk hu.reg
  have hex : ¬∀ x ∈ ball Γ v, Four E x := fun hit => fail (h.stop sc hu hv hit)
  push Not at hex
  obtain ⟨x,hx,hn⟩ := hex
  have hc := missing_mass sc hu.reg hv hx hn
  have hp := size_pos.mpr hu.reg.ne
  have hm := size_pos.mp ((mul_pos (exp_pos _) hp).trans_le ((le_div_iff₀ hp).mp hc))
  have ht : exp (-L) ≤ required L t := by
    unfold required
    linarith only [exp_pos (-L),exp_le_exp.mpr (by linarith only [h.nonneg] :
      -L ≤ -L+t/100000)]
  have hd := ht.trans h.den
  have hr := size_pos.mpr h.reg.ne
  have he := size_pos.mp ((mul_pos (exp_pos _) hr).trans_le ((le_div_iff₀ hr).mp hd))
  obtain ⟨s,hs,_,Λ,w,hw,card,charge,y,g⟩ := missing_gain sc ha rk h.reg hu he h.sub hm
    (filter_subset _ _) hd hc (by rw [no_pairs,mul_zero]; norm_num)
  have ht' := (exp_pos _).trans_le ht
  refine ⟨_,Λ,t+s,w,by linarith only [hs],h.advance sc hs hw card charge y ?_⟩
  exact boost_freq hs ht' h.reg he (by linarith only [ht',h.den]) g

/-- Dense fourfold differences on arbitrary finite abelian groups. -/
theorem density (sc : Scale L a) (bigA : 10^450 ≤ a) 
    (dens : 2*exp (-L) ≤ size X / size (univ : Finset G)) : ContainsBall X L a := by
  by_contra fail
  have iter (n : ℕ) : ∃ E Γ t r, (n:ℝ) ≤ t ∧ Track X E Γ L a t r := by
    induction n with
    | zero =>
      refine ⟨X,∅,0,1,by norm_num,⟨⟨le_rfl,?_,empty_reg,?_,?_,?_,le_rfl⟩,fun _ h => h⟩⟩
      · rw [ball_empty]
        exact subset_univ _
      · simp [size]
      · simp [Paid]
      · simpa only [required,zero_div,add_zero,ball_empty] using dens
    | succ n ih =>
      obtain ⟨E,Γ,t,r,h,p⟩ := ih
      obtain ⟨F,Λ,z,v,b,g⟩ := p.next sc bigA fail
      exact ⟨F,Λ,z,v,by push_cast; linarith,g⟩
  obtain ⟨n,hn⟩ := exists_nat_gt (100000*L)
  obtain ⟨E,Γ,t,r,h,p⟩ := iter n
  exact hn.not_ge (h.trans p.cap)


end FourTerm.DA
