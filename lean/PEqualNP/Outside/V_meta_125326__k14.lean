import PEqualNP.Defs
namespace PEqualNP.Outside.V_meta_125326__k14_aux
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open Nat renaming beq → F, lor → I, land → U, eq_of_testBit_eq → X, testBit_land → jy, beq_eq → jv, testBit_lor → jz, succ → jc, testBit_xor → jf, testBit_two_pow_sub_one → ji, or_comm → jn, and_comm → jr, sub → js, and_self → jB, ble → jD, and_assoc → jF, xor → jH, mul_comm → jL, pow_succ → jM, lt_of_succ_lt_succ → jN, div_lt_of_lt_mul → jS, le_of_not_lt → xx, ble_eq → xc, testBit_div_two_pow → xe, testBit_mod_two_pow → xf, xor_assoc → xo, or_zero → xp, succ_lt_succ → xw, zero_lt_succ → xA, or_assoc → xC, xor_self → xE, zero_or → xF, add → xG, rec → xI
open Or renaming inr → G, inl → V
open Finset renaming mem_insert → H, mem_singleton → N, card_insert_of_notMem → O, mem_filter → Y, mem_union_right → jj, mem_union_left → jx, insert_subset_insert → jg, card_singleton → jk, mem_insert_self → jl, mem_erase → jo, mem_insert_of_mem → jp, card_union_le → jC, card_insert_le → jG, mem_singleton_self → jO, subset_union_right → jP, insert_eq_of_mem → jY, erase_subset → jZ, mem_union → xj, singleton_subset_iff → xy, mem_image_of_mem → xd, filter_insert → xl, pair_comm → xu
open Bool renaming false_eq_true → J, rec → Z, not_true → jt, or_eq_true → jE, and_eq_true_iff → jI, eq_false_iff → xz, not_eq_true' → xh, not_false → xi, and_eq_true → xk, and_self → xn, and_false → xD
open List renaming mem_toFinset → jq, length_cons → ja, toFinset_card_of_nodup → jb, nodup_cons → jd, mem_cons → je, getD_eq_getElem?_getD → jh, length_map → jm, getElem_mem → ju, map_cons → jw, mem_map → jA, getElem?_eq_getElem → jJ, mem_cons_of_mem → jK, any_eq_true → jQ, rec → jR, toFinset_cons → jT, mem_append → jU, sum_cons → jW, eq_nil_of_length_eq_zero → jX, any_append → xv, append_assoc → xq, mem_filter → xg, all_eq_true → xm, getD_cons_succ → xr, getD_cons_zero → xt, nil_append → xB, range → xH
open Prod renaming snd → jV
abbrev F0 := Finset
abbrev L0 := List
abbrev B0 := Bool
section LiveT
variable {α:Type} [DecidableEq α] (bop:α->α->F0 α) (uop:α->F0 α) (goal:α)
def yi:ℕ->ℕ->F0 α->Prop
 | 0,_,av=>goal∈av
 | k+1,t,av=>yi k t av∨
     (∃ a∈av,∃ b∈av,a≠b∧∃ z∈bop a b,yi k t (insert z av))∨
     (1<=t∧∃ a∈av,∃ z∈uop a,yi k (t - 1) (insert z av))
def yb:ℕ->ℕ->F0 α->F0 α->Prop
 | 0,_,av0,av=>av⊆av0
 | u+1,t,av0,av=>yb u t av0 av∨
     (∃ a∈av0,∃ b∈av0,a≠b∧∃ z∈bop a b,yb u t (insert z av0) av)∨
     (1<=t∧∃ a∈av0,∃ z∈uop a,yb u (t - 1) (insert z av0) av)
def qW (vh:B0) (A:F0 α) (z:α):Prop:=
 match vh with
 | false=>∃ a b,a≠b∧A={a,b}∧z∈bop a b
 | true=>∃ a,A={a}∧z∈uop a
def yB (s:F0 α) (vh:B0) (z:α) (s':F0 α):Prop:=
 ∃ A xR:F0 α,qW bop uop vh A z∧z∉s∧s=A ∪ xR∧s'=insert z xR
def xT:L0 (B0 × α)->ℕ->F0 α->Prop
 | [],_,s=>s={goal}
 | (false,z)::zs,t,s=>∃ s',yB bop uop s false z s'∧xT zs t s'
 | (true,z)::zs,t,s=>1<=t∧∃ s',yB bop uop s true z s'∧xT zs (t - 1) s'
variable {bop uop goal}
theorem buildT_mono_k {k n t:ℕ} {av:F0 α} (h:yi bop uop goal k t av) (hle:k<=n):
   yi bop uop goal n t av:=by
 induction hle with
 | refl=>exact h
 | step _ ih=>exact V ih
theorem buildT_mono_t {k t1 t2:ℕ} {av:F0 α} (h:yi bop uop goal k t1 av) (hle:t1<=t2):
   yi bop uop goal k t2 av:=by
 induction k generalizing t1 t2 av with
 | zero=>exact h
 | succ k ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (ih skip hle)
   · exact G (V ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
   · exact G (G ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem qu {k t:ℕ} {av:F0 α} (h:yi bop uop goal k t av):
   yi bop uop goal k (min t k) av:=by
 induction k generalizing t av with
 | zero=>exact h
 | succ k ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (buildT_mono_t (ih skip) (by omega))
   · exact G (V ⟨a,ha,b,hb,hab,z,hz,buildT_mono_t (ih tail) (by omega)⟩)
   · have hsub:min (t - 1) k=min t (k+1) - 1:=by omega
     exact G (G ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem vF {k t:ℕ} {av1 av2:F0 α} (h:yi bop uop goal k t av1) (hsub:av1⊆av2):
   yi bop uop goal k t av2:=by
 induction k generalizing t av1 av2 with
 | zero=>exact hsub h
 | succ k ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (ih skip hsub)
   · exact G (V ⟨a,hsub ha,b,hsub hb,hab,z,hz,ih tail (jg z hsub)⟩)
   · exact G (G ⟨ht,a,hsub ha,z,hz,ih tail (jg z hsub)⟩)
theorem aq {u t1 t2:ℕ} {av0 av:F0 α}
   (h:yb bop uop u t1 av0 av) (hle:t1<=t2):yb bop uop u t2 av0 av:=by
 induction u generalizing t1 t2 av0 with
 | zero=>exact h
 | succ u ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (ih skip hle)
   · exact G (V ⟨a,ha,b,hb,hab,z,hz,ih tail hle⟩)
   · exact G (G ⟨by omega,a,ha,z,hz,ih tail (by omega)⟩)
theorem yW {u t:ℕ} {av0 av1 av2:F0 α}
   (h:yb bop uop u t av0 av1) (hsub:av2⊆av1):yb bop uop u t av0 av2:=by
 induction u generalizing t av0 with
 | zero=>exact hsub.trans h
 | succ u ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (ih skip)
   · exact G (V ⟨a,ha,b,hb,hab,z,hz,ih tail⟩)
   · exact G (G ⟨ht,a,ha,z,hz,ih tail⟩)
theorem vV {u m tu tm:ℕ} {av0 av:F0 α}
   (hr:yb bop uop u tu av0 av) (hb:yi bop uop goal m tm av):
   yi bop uop goal (u+m) (tu+tm) av0:=by
 induction u generalizing tu av0 with
 | zero=>simpa using buildT_mono_t (vF hb hr) (Nat.le_add_left tm tu)
 | succ u ih=>
   rw [Nat.succ_add]
   rcases hr with skip | ⟨a,ha,b,hb',hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · exact V (ih skip)
   · exact G (V ⟨a,ha,b,hb',hab,z,hz,ih tail⟩)
   · have hsub:tu - 1+tm=tu+tm - 1:=by omega
     exact G (G ⟨by omega,a,ha,z,hz,hsub ▸ ih tail⟩)
theorem vs {u t:ℕ} {av0 av:F0 α} (h:yb bop uop u t av0 av):
   yb bop uop (u+1) t av0 av:=V h
theorem vB {u t:ℕ} {av0 av:F0 α} (h:yb bop uop u t av0 av)
   {a b z:α} (ha:a∈av) (hb:b∈av) (hab:a≠b) (hz:z∈bop a b):
   yb bop uop (u+1) t av0 (insert z av):=by
 induction u generalizing t av0 with
 | zero=>exact G (V ⟨a,h ha,b,h hb,hab,z,hz,jg z h⟩)
 | succ u ih=>
   rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨ht,x,hx,w,hw,tail⟩
   · exact V (ih skip)
   · exact G (V ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
   · exact G (G ⟨ht,x,hx,w,hw,ih tail⟩)
theorem vC {u t:ℕ} {av0 av:F0 α} (h:yb bop uop u t av0 av)
   {a z:α} (ha:a∈av) (hz:z∈uop a):
   yb bop uop (u+1) (t+1) av0 (insert z av):=by
 induction u generalizing t av0 with
 | zero=>exact G (G ⟨Nat.succ_pos t,a,h ha,z,hz,jg z h⟩)
 | succ u ih=>
   rcases h with skip | ⟨x,hx,y,hy,hxy,w,hw,tail⟩ | ⟨ht,x,hx,w,hw,tail⟩
   · exact V (ih skip)
   · exact G (V ⟨x,hx,y,hy,hxy,w,hw,ih tail⟩)
   · have hsub:t - 1+1=t:=by omega
     exact G (G ⟨by omega,x,hx,w,hw,by simpa [hsub] using ih tail⟩)
theorem zt {u t:ℕ} {av0 s s':F0 α} {vh:B0} {z:α}
   (hr:yb bop uop u t av0 s) (hs:yB bop uop s vh z s'):
   yb bop uop (u+1) (t+vh.toNat) av0 s':=by
 rcases hs with ⟨A,xR,hok,_,hseq,rfl⟩
 have hsub:xR⊆s:=hseq ▸ jP
 cases vh with
 | false=>
   rcases hok with ⟨a,b,hab,rfl,hz⟩
   have ha:a∈s:=hseq ▸ jx _ (by simp)
   have hb:b∈s:=hseq ▸ jx _ (by simp)
   simpa using yW (vB hr ha hb hab hz) (jg z hsub)
 | true=>
   rcases hok with ⟨a,rfl,hz⟩
   have ha:a∈s:=hseq ▸ jx _ (by simp)
   simpa using yW (vC hr ha hz) (jg z hsub)
theorem vw {zs:L0 (B0 × α)} {t1 t2:ℕ} {s:F0 α}
   (h:xT bop uop goal zs t1 s) (hle:t1<=t2):xT bop uop goal zs t2 s:=by
 induction zs generalizing t1 t2 s with
 | nil=>exact h
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',hs,htl⟩
     exact ⟨s',hs,ih htl hle⟩
   | true=>
     rcases h with ⟨ht,s',hs,htl⟩
     exact ⟨by omega,s',hs,ih htl (by omega)⟩
theorem vT {k t:ℕ} {av:F0 α} (h:yi bop uop goal k t av):
   ∃ zs:L0 (B0 × α),zs.length<=k∧∃ s⊆av,xT bop uop goal zs t s:=by
 induction k generalizing t av with
 | zero=>exact ⟨[],Nat.le_refl 0,{goal},xy.mpr h,rfl⟩
 | succ k ih=>
   rcases h with skip | ⟨a,ha,b,hb,hab,z,hz,tail⟩ | ⟨ht,a,ha,z,hz,tail⟩
   · obtain ⟨zs,hlen,s,hs,htr⟩:=ih skip
     exact ⟨zs,Nat.le_succ_of_le hlen,s,hs,htr⟩
   · obtain ⟨zs,hlen,s1,hs1,htr⟩:=ih tail
     by_cases sub:s1⊆av
     · exact ⟨zs,Nat.le_succ_of_le hlen,s1,sub,htr⟩
     · have hzmem:z∈s1:=by
         by_contra hn; apply sub; intro u hu
         rcases H.mp (hs1 hu) with rfl | ok
         · exact False.elim (hn hu)
         · exact ok
       have hzout:z∉av:=fun hh=>sub ((jY hh) ▸ hs1)
       let xR:=s1.erase z
       have hrest:xR⊆av:=by
         intro u hu; have hu':=jo.mp hu
         exact (H.mp (hs1 hu'.2)).resolve_left hu'.1
       let s:F0 α:=({a,b}:F0 α) ∪ xR
       have hs:s⊆av:=Finset.union_subset (Finset.insert_subset ha (xy.mpr hb)) hrest
       refine ⟨(false,z)::zs,Nat.succ_le_succ hlen,s,hs,insert z xR,
         ⟨{a,b},xR,⟨a,b,hab,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩
       simpa [xR,Finset.insert_erase hzmem] using htr
   · obtain ⟨zs,hlen,s1,hs1,htr⟩:=ih tail
     by_cases sub:s1⊆av
     · exact ⟨zs,Nat.le_succ_of_le hlen,s1,sub,vw htr (by omega)⟩
     · have hzmem:z∈s1:=by
         by_contra hn; apply sub; intro u hu
         rcases H.mp (hs1 hu) with rfl | ok
         · exact False.elim (hn hu)
         · exact ok
       have hzout:z∉av:=fun hh=>sub ((jY hh) ▸ hs1)
       let xR:=s1.erase z
       have hrest:xR⊆av:=by
         intro u hu; have hu':=jo.mp hu
         exact (H.mp (hs1 hu'.2)).resolve_left hu'.1
       let s:F0 α:={a} ∪ xR
       have hs:s⊆av:=Finset.union_subset (xy.mpr ha) hrest
       refine ⟨(true,z)::zs,Nat.succ_le_succ hlen,s,hs,ht,insert z xR,
         ⟨{a},xR,⟨a,rfl,hz⟩,fun hm=>hzout (hs hm),rfl,rfl⟩,?_⟩
       simpa [xR,Finset.insert_erase hzmem] using htr
theorem zy {zs:L0 (B0 × α)} {t:ℕ} {s:F0 α}
   (h:xT bop uop goal zs t s):yi bop uop goal zs.length t s:=by
 induction zs generalizing t s with
 | nil=>change s={goal} at h; rw [h]; exact jO goal
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,hab,rfl,hz⟩,_,hseq,rfl⟩,htl⟩
     have hb:=ih htl
     have hsub:insert z xR⊆insert z s:=jg z (hseq ▸ jP)
     exact G (V ⟨a,hseq ▸ jx _ (by simp),
       b,hseq ▸ jx _ (by simp),hab,z,hz,vF hb hsub⟩)
   | true=>
     rcases h with ⟨ht,s',⟨A,xR,⟨a,rfl,hz⟩,_,hseq,rfl⟩,htl⟩
     have hb:=ih htl
     have hsub:insert z xR⊆insert z s:=jg z (hseq ▸ jP)
     exact G (G ⟨ht,a,hseq ▸ jx _ (by simp),z,hz,vF hb hsub⟩)
theorem yc {zs:L0 (B0 × α)} {t:ℕ} {s:F0 α}
   (h:xT bop uop goal zs t s):s.card<=zs.length+1:=by
 induction zs generalizing t s with
 | nil=>change s={goal} at h; simp [h]
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,_,rfl,_⟩,hout,rfl,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (jj _ hm)
     have ht:=ih htl; rw [O hzr] at ht
     have hu:=jC ({a,b}:F0 α) xR
     have h1:=jG a {b}; simp only [jk] at h1
     simp only [ja]; omega
   | true=>
     rcases h with ⟨_,s',⟨A,xR,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (jj _ hm)
     have ht:=ih htl; rw [O hzr] at ht
     have hu:=jC ({a}:F0 α) xR
     simp only [jk,ja] at hu ⊢; omega
theorem zx (D:α->Prop) (hd:D goal)
   (hbop:∀ a b,∀ z∈bop a b,D z->D a∨D b)
   (huop:∀ a,∀ z∈uop a,D z->D a)
   {zs:L0 (B0 × α)} {t:ℕ} {s:F0 α} (h:xT bop uop goal zs t s):
   ∃ w∈s,D w:=by
 induction zs generalizing t s with
 | nil=>change s={goal} at h; exact ⟨goal,by simp [h],hd⟩
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,htl⟩
     obtain ⟨w,hw,hD⟩:=ih htl
     rcases H.mp hw with rfl | hw
     · rcases hbop a b w hz hD with ha | hb
       · exact ⟨a,jx _ (by simp),ha⟩
       · exact ⟨b,jx _ (by simp),hb⟩
     · exact ⟨w,jj _ hw,hD⟩
   | true=>
     rcases h with ⟨_,s',⟨A,xR,⟨a,rfl,hz⟩,_,rfl,rfl⟩,htl⟩
     obtain ⟨w,hw,hD⟩:=ih htl
     rcases H.mp hw with rfl | hw
     · exact ⟨a,jx _ (by simp),huop a w hz hD⟩
     · exact ⟨w,jj _ hw,hD⟩
theorem zR (D:α->Prop) (hd:D goal)
   (hbop:∀ a b,∀ z∈bop a b,D z->D a∨D b)
   {zs:L0 (B0 × α)} {s:F0 α} (h:xT bop uop goal zs 0 s):
   ∃ w∈s,D w:=by
 induction zs generalizing s with
 | nil=>change s={goal} at h; exact ⟨goal,by simp [h],hd⟩
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,_,rfl,hz⟩,_,rfl,rfl⟩,htl⟩
     obtain ⟨w,hw,hD⟩:=ih htl
     rcases H.mp hw with rfl | hw
     · rcases hbop a b w hz hD with ha | hb
       · exact ⟨a,jx _ (by simp),ha⟩
       · exact ⟨b,jx _ (by simp),hb⟩
     · exact ⟨w,jj _ hw,hD⟩
   | true=>
     rcases h with ⟨ht,_⟩; omega
theorem vf (D:α->Prop) (hd:D goal)
   (hbop:∀ a b,∀ z∈bop a b,D z->D a∨D b)
   {zs:L0 (B0 × α)} {t:ℕ} {s:F0 α}
   (h:xT bop uop goal zs t s) (hc:s.card=zs.length+1):
   ∃ w∈s,D w:=by
 induction zs generalizing t s with
 | nil=>change s={goal} at h; exact ⟨goal,by simp [h],hd⟩
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,_,rfl,hz⟩,hout,rfl,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (jj _ hm)
     have ht:=yc htl; rw [O hzr] at ht
     have hu:=jC ({a,b}:F0 α) xR
     have h1:=jG a {b}; simp only [jk] at h1
     have hcard':(insert z xR).card=zs.length+1:=by
       rw [O hzr]; simp only [ja] at hc; omega
     obtain ⟨w,hw,hD⟩:=ih htl hcard'
     rcases H.mp hw with rfl | hw
     · rcases hbop a b w hz hD with ha | hb
       · exact ⟨a,jx _ (by simp),ha⟩
       · exact ⟨b,jx _ (by simp),hb⟩
     · exact ⟨w,jj _ hw,hD⟩
   | true=>
     rcases h with ⟨_,s',⟨A,xR,⟨a,rfl,_⟩,hout,rfl,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (jj _ hm)
     have ht:=yc htl; rw [O hzr] at ht
     have hu:=jC ({a}:F0 α) xR
     simp only [jk,ja] at hu hc; omega
end LiveT
section PorT
variable (bop:ℕ->ℕ->F0 ℕ) (uop:ℕ->F0 ℕ) (goal:ℕ)
def vl (ls:ℕ) (s:F0 ℕ) (vh:B0) (z:ℕ) (s':F0 ℕ):Prop:=
 ∃ A xR:F0 ℕ,qW bop uop vh A z∧(ls=0∨ls∈A∨ls < z)∧
   z∉s∧s=A ∪ xR∧s'=insert z xR
def yI:ℕ->L0 (B0 × ℕ)->ℕ->F0 ℕ->Prop
 | _,[],_,s=>s={goal}
 | ls,(false,z)::zs,t,s=>∃ s',vl bop uop ls s false z s'∧yI z zs t s'
 | ls,(true,z)::zs,t,s=>1<=t∧∃ s',vl bop uop ls s true z s'∧yI z zs (t - 1) s'
variable {bop uop goal}
theorem yp {ls:ℕ} {zs:L0 (B0 × ℕ)} {t:ℕ} {s:F0 ℕ}
   (h:yI bop uop goal ls zs t s):xT bop uop goal zs t s:=by
 induction zs generalizing ls t s with
 | nil=>exact h
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',⟨A,xR,hok,_,hz,hs,hs'⟩,htl⟩
     exact ⟨s',⟨A,xR,hok,hz,hs,hs'⟩,ih htl⟩
   | true=>
     rcases h with ⟨ht,s',⟨A,xR,hok,_,hz,hs,hs'⟩,htl⟩
     exact ⟨ht,s',⟨A,xR,hok,hz,hs,hs'⟩,ih htl⟩
theorem qc {ls:ℕ} {zs:L0 (B0 × ℕ)} {t1 t2:ℕ} {s:F0 ℕ}
   (h:yI bop uop goal ls zs t1 s) (hle:t1<=t2):yI bop uop goal ls zs t2 s:=by
 induction zs generalizing ls t1 t2 s with
 | nil=>exact h
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',hs,htl⟩
     exact ⟨s',hs,ih htl hle⟩
   | true=>
     rcases h with ⟨ht,s',hs,htl⟩
     exact ⟨by omega,s',hs,ih htl (by omega)⟩
theorem vU {ls:ℕ} {zs:L0 (B0 × ℕ)} {t:ℕ} {s:F0 ℕ}
   (h:yI bop uop goal ls zs t s):yI bop uop goal ls zs (min t zs.length) s:=by
 induction zs generalizing ls t s with
 | nil=>exact h
 | cons p zs ih=>
   rcases p with ⟨u,z⟩
   cases u with
   | false=>
     rcases h with ⟨s',hs,htl⟩
     exact ⟨s',hs,qc (ih htl) (by simp only [ja]; omega)⟩
   | true=>
     rcases h with ⟨ht,s',hs,htl⟩
     have hsub:min (t - 1) zs.length=min t (zs.length+1) - 1:=by omega
     exact ⟨by simp only [ja]; omega,s',hs,by simpa [ja,hsub] using ih htl⟩
lemma qx {s0 s1 s2:F0 ℕ} {u1 u2:B0} {z1 z2:ℕ}
   (h1:yB bop uop s0 u1 z1 s1) (h2:yB bop uop s1 u2 z2 s2)
   (hnot:¬ vl bop uop z1 s1 u2 z2 s2):
   (∃ s'⊆s0,yB bop uop s' u1 z1 s2)∨
   (z2 < z1∧∃ sm,yB bop uop s0 u2 z2 sm∧yB bop uop sm u1 z1 s2):=by
 rcases h1 with ⟨A1,r1,hok1,hz1_0,hs0,hs1⟩
 rcases h2 with ⟨A2,r2,hok2,hz2_1,hs1',hs2⟩
 have hne:z1≠z2:=fun he=>hz2_1 (hs1 ▸ he ▸ jl _ _)
 have hcond:¬ (z1=0∨z1∈A2∨z1 < z2):=fun hc=>
   hnot ⟨A2,r2,hok2,hc,hz2_1,hs1',hs2⟩
 have hz1_nA2:z1∉A2:=fun hm=>hcond (G (V hm))
 have hlt:z2 < z1:=by
   have hle:z2<=z1:=xx (fun h=>hcond (G (G h)))
   omega
 have hz1_r2:z1∈r2:=by
   have hm:z1∈A2 ∪ r2:=hs1' ▸ hs1 ▸ jl _ _
   exact (xj.mp hm).resolve_left hz1_nA2
 let Q:=r2.erase z1
 have hz1_nQ:z1∉Q:=Finset.notMem_erase z1 r2
 have hr2_eq:r2=insert z1 Q:=(Finset.insert_erase hz1_r2).symm
 have hz1_nr1:z1∉r1:=fun hm=>hz1_0 (hs0 ▸ jj _ hm)
 have hr1_eq:r1=A2 ∪ Q:=by
   ext x
   have hmem:x∈insert z1 r1↔x∈insert z1 (A2 ∪ Q):=by
     have:insert z1 r1=A2 ∪ insert z1 Q:=by rw [← hs1,hs1',← hr2_eq]
     rw [this,Finset.union_insert]
   by_cases hx:x=z1
   · subst hx; simp [hz1_nr1,hz1_nA2,hz1_nQ]
   · simpa [H,hx] using hmem
 by_cases hz2_0:z2∈s0
 · left
   have hz2_nr1:z2∉r1:=fun hm=>hz2_1 (hs1 ▸ jp hm)
   have hz2_A1:z2∈A1:=(xj.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
   refine ⟨A1 ∪ Q,?_,A1,insert z2 Q,hok1,?_,?_,?_⟩
   · rw [hs0,hr1_eq]; exact Finset.union_subset_union_right jP
   · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ jP)) hm)
   · ext x; simp only [xj,H]
     constructor
     · rintro (h | h)
       · exact V h
       · exact G (G h)
     · rintro (h | rfl | h)
       · exact V h
       · exact V hz2_A1
       · exact G h
   · rw [hs2,hr2_eq,Finset.insert_comm]
 · right
   refine ⟨hlt,insert z2 (A1 ∪ Q),
     ⟨A2,A1 ∪ Q,hok2,hz2_0,?_,rfl⟩,
     ⟨A1,insert z2 Q,hok1,?_,?_,?_⟩⟩
   · rw [hs0,hr1_eq]; ext x; simp only [xj]; tauto
   · intro hm; rcases H.mp hm with he | hm'
     · exact hne he
     · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ jP)) hm')
   · rw [Finset.union_insert]
   · rw [hs2,hr2_eq,Finset.insert_comm]
def vN:L0 ℕ->L0 ℕ->Prop
 | [],[]=>False
 | a::xs,b::ys=>a < b∨(a=b∧vN xs ys)
 | _,_=>False
lemma zk (pfx:L0 ℕ) {xs ys:L0 ℕ} (h:vN xs ys):
   vN (pfx++xs) (pfx++ys):=by
 induction pfx with
 | nil=>exact h
 | cons a pfx ih=>exact G ⟨rfl,ih⟩
lemma ql:∀ (t:ℕ) (P:L0 ℕ->Prop),
   (∃ xs,xs.length=t∧P xs)->
   ∃ xs,xs.length=t∧P xs∧∀ ys,ys.length=t->P ys->¬ vN ys xs:=by
 intro t; induction t with
 | zero=>
   intro P ⟨xs,hlen,hP⟩
   have hx:xs=[]:=jX hlen
   subst hx
   exact ⟨[],rfl,hP,fun ys hly _=>by rw [jX hly]; exact id⟩
 | succ t ih=>
   intro P hex
   classical
   have hex_hd:∃ a:ℕ,∃ tl:L0 ℕ,tl.length=t∧P (a::tl):=by
     rcases hex with ⟨xs,hlen,hP⟩
     cases xs with
     | nil=>simp at hlen
     | cons a tl=>exact ⟨a,tl,jc.inj hlen,hP⟩
   let a0:=Nat.find hex_hd
   have ha0:∃ tl:L0 ℕ,tl.length=t∧P (a0::tl):=Nat.find_spec hex_hd
   obtain ⟨tl0,htl_len,htl_P,htl_min⟩:=ih (fun tl=>P (a0::tl)) ha0
   refine ⟨a0::tl0,by simp [htl_len],htl_P,fun ys hly hPy hlex=>?_⟩
   cases ys with
   | nil=>simp at hly
   | cons b yt=>
     rcases hlex with hlt | ⟨rfl,hlex'⟩
     · exact Nat.find_min hex_hd hlt ⟨yt,jc.inj hly,hPy⟩
     · exact htl_min yt (jc.inj hly) hPy hlex'
def yx:L0 (B0 × ℕ)->ℕ
 | []=>0
 | (u,_)::zs=>u.toNat+yx zs
lemma vW (p q:L0 (B0 × ℕ)):yx (p++q)=yx p+yx q:=by
 induction p with
 | nil=>simp [yx]
 | cons a p ih=>rcases a with ⟨u,z⟩; simp [yx,ih,Nat.add_assoc]
def yo (bop:ℕ->ℕ->F0 ℕ) (uop:ℕ->F0 ℕ):
   L0 (B0 × ℕ)->F0 ℕ->F0 ℕ->Prop
 | [],s0,s=>s=s0
 | (u,z)::zs,s0,s=>∃ sm,yB bop uop s0 u z sm∧yo bop uop zs sm s
lemma zD {p q:L0 (B0 × ℕ)} {s0 s1 s2:F0 ℕ}
   (h1:yo bop uop p s0 s1) (h2:yo bop uop q s1 s2):
   yo bop uop (p++q) s0 s2:=by
 induction p generalizing s0 with
 | nil=>subst h1; exact h2
 | cons a p ih=>
   rcases a with ⟨u,z⟩
   rcases h1 with ⟨sm,hs,htr⟩
   exact ⟨sm,hs,ih htr⟩
lemma vt {p q:L0 (B0 × ℕ)} {t:ℕ} {s0 s1:F0 ℕ}
   (h1:yo bop uop p s0 s1) (h2:xT bop uop goal q t s1):
   xT bop uop goal (p++q) (yx p+t) s0:=by
 induction p generalizing s0 with
 | nil=>subst h1; simpa [yx] using h2
 | cons a p ih=>
   rcases a with ⟨u,z⟩
   rcases h1 with ⟨sm,hs,htr⟩
   cases u with
   | false=>
     simpa [yx] using ⟨sm,hs,ih htr⟩
   | true=>
     have hsub:1+yx p+t - 1=yx p+t:=by omega
     exact ⟨by simp [yx]; omega,sm,hs,by simpa [yx,Nat.add_assoc,hsub] using ih htr⟩
lemma zd {p:L0 (B0 × ℕ)} {av0 s0 s:F0 ℕ}
   (hsub:s0⊆av0) (h:yo bop uop p s0 s):
   yb bop uop p.length (yx p) av0 s:=by
 have go:∀ (p:L0 (B0 × ℕ)) (u tu:ℕ) (s1 s2:F0 ℕ),
     yb bop uop u tu av0 s1->yo bop uop p s1 s2->
     yb bop uop (u+p.length) (tu+yx p) av0 s2:=by
   intro p; induction p with
   | nil=>intro u tu s1 s2 hr heq; subst heq; simpa [yx] using hr
   | cons a p ih=>
     rcases a with ⟨isU,z⟩
     intro u tu s1 s2 hr ⟨sm,hst,htr⟩
     have hr':=zt hr hst
     have res:=ih (u+1) (tu+isU.toNat) sm s2 hr' htr
     simpa [ja,yx,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using res
 simpa using go p 0 0 s0 s hsub h
lemma zB {len_min t_tot:ℕ} {av0 s0:F0 ℕ} {full_zs:L0 (B0 × ℕ)}
   (hs0:s0⊆av0)
   (hmin_len:∀ zs,zs.length < len_min->∀ s⊆av0,¬ xT bop uop goal zs t_tot s)
   (hmin_lex:∀ ys,ys.length=len_min->
     (∃ s'⊆av0,xT bop uop goal ys t_tot s')->¬ vN (ys.map jV) (full_zs.map jV)):
   ∀ (sfx pfx:L0 (B0 × ℕ)) (t_rem:ℕ) (s:F0 ℕ),
     pfx++sfx=full_zs->
     full_zs.length=len_min->
     yx pfx+t_rem<=t_tot->
     yo bop uop pfx s0 s->
     xT bop uop goal sfx t_rem s->
     yI bop uop goal ((pfx.map jV).getLastD 0) sfx t_rem s:=by
 intro sfx; induction sfx with
 | nil=>intro pfx t_rem s _ _ _ _ htr; exact htr
 | cons p2 sfx ih=>
   rcases p2 with ⟨u2,z2⟩
   intro pfx t_rem s heq_full hlen htb hreach htr
   have hstep_data:(u2=true->1<=t_rem)∧
       ∃ s_next,yB bop uop s u2 z2 s_next∧xT bop uop goal sfx (t_rem - u2.toNat) s_next:=by
     cases u2 with
     | false=>
       rcases htr with ⟨s_next,hst2,htl⟩
       exact ⟨(fun h=>by cases h),s_next,hst2,by simpa using htl⟩
     | true=>
       rcases htr with ⟨ht1,s_next,hst2,htl⟩
       exact ⟨fun _=>ht1,s_next,hst2,by simpa using htl⟩
   obtain ⟨hu2_t,s_next,hst2,htr_tl⟩:=hstep_data
   have hpor2:vl bop uop ((pfx.map jV).getLastD 0) s u2 z2 s_next:=by
     cases hpeq:pfx.reverse with
     | nil=>
       have hp:pfx=[]:=List.reverse_eq_nil_iff.mp hpeq
       subst hp
       rcases hst2 with ⟨A,xR,hok,hz,hs,hs'⟩
       exact ⟨A,xR,hok,V rfl,hz,hs,hs'⟩
     | cons p1 prev_rev=>
       rcases p1 with ⟨u1,z1⟩
       have hp:pfx=prev_rev.reverse++[(u1,z1)]:=by
         have:=congrArg List.reverse hpeq; simpa using this
       have hlast:(pfx.map jV).getLastD 0=z1:=by rw [hp]; simp
       rw [hlast]
       by_contra hnot
       have hsplit:∃ s_prev,yo bop uop prev_rev.reverse s0 s_prev∧yB bop uop s_prev u1 z1 s:=by
         rw [hp] at hreach
         have go:∀ L s_cur,yo bop uop (L++[(u1,z1)]) s_cur s->
             ∃ s_prev,yo bop uop L s_cur s_prev∧yB bop uop s_prev u1 z1 s:=by
           intro L; induction L with
           | nil=>
             intro s_cur hr
             simp only [xB] at hr
             rcases hr with ⟨sm,hs1,hsm⟩
             change s=sm at hsm; subst hsm
             exact ⟨s_cur,rfl,hs1⟩
           | cons a us ihp=>
             rcases a with ⟨ua,za⟩
             intro s_cur hr
             rcases hr with ⟨sm,hsu,htr_u⟩
             obtain ⟨s_prev,htr_p,hst1⟩:=ihp sm htr_u
             exact ⟨s_prev,⟨sm,hsu,htr_p⟩,hst1⟩
         exact go prev_rev.reverse s0 hreach
       obtain ⟨s_prev,hr_prev,hst1⟩:=hsplit
       have huc_pfx:yx pfx=yx prev_rev.reverse+u1.toNat:=by
         rw [hp,vW]; simp [yx]
       rcases qx hst1 hst2 hnot with ⟨s',hs'sub,hst_short⟩ | ⟨hlt,sm,hst_a,hst_b⟩
       · have hr_av:yb bop uop prev_rev.reverse.length (yx prev_rev.reverse) av0 s':=
           yW (zd hs0 hr_prev) hs'sub
         have htr_short:xT bop uop goal ((u1,z1)::sfx) (u1.toNat+(t_rem - u2.toNat)) s':=by
           cases u1 with
           | false=>exact ⟨s_next,hst_short,by simpa using htr_tl⟩
           | true=>exact ⟨by simp,s_next,hst_short,by simpa using htr_tl⟩
         have hb_tl:=zy htr_short
         have hb_all:=vV hr_av hb_tl
         have htb':yx prev_rev.reverse+(u1.toNat+(t_rem - u2.toNat))<=t_tot:=by
           cases u2 with
           | false=>simp at*; omega
           | true=>have:=hu2_t rfl; simp at*; omega
         obtain ⟨zs',hzs'_le,s_w,hs_w,htr_w⟩:=vT (buildT_mono_t hb_all htb')
         have hlt_t:zs'.length < len_min:=by
           rw [← heq_full,hp] at hlen; simp only [List.length_append,ja,List.length_nil] at hlen hzs'_le ⊢; omega
         exact hmin_len zs' hlt_t s_w hs_w htr_w
       · let ys:=prev_rev.reverse++((u2,z2)::(u1,z1)::sfx)
         have htail_sw:xT bop uop goal ((u2,z2)::(u1,z1)::sfx) (u1.toNat+t_rem) s_prev:=by
           cases u2 with
           | false=>
             cases u1 with
             | false=>exact ⟨sm,hst_a,s_next,hst_b,by simpa using htr_tl⟩
             | true=>exact ⟨sm,hst_a,by simp,s_next,hst_b,by simpa using htr_tl⟩
           | true=>
             have h1:=hu2_t rfl
             cases u1 with
             | false=>exact ⟨by simp; omega,sm,hst_a,s_next,hst_b,by simpa using htr_tl⟩
             | true=>
               have hsub:true.toNat+t_rem - 1 - 1=t_rem - 1:=by simp
               exact ⟨by simp,sm,hst_a,by simp; omega,s_next,hst_b,by simpa [hsub] using htr_tl⟩
         have htr_ys:xT bop uop goal ys t_tot s0:=
           vw (vt hr_prev htail_sw) (by omega)
         have hlen_ys:ys.length=len_min:=by
           rw [← heq_full,hp] at hlen; simp only [ys,List.length_append,ja,List.length_nil] at hlen ⊢; omega
         have hlex:vN (ys.map jV) (full_zs.map jV):=by
           have heq:full_zs=prev_rev.reverse++((u1,z1)::(u2,z2)::sfx):=by rw [← heq_full,hp]; simp
           rw [heq]; simp only [ys,List.map_append,jw]
           exact zk (prev_rev.reverse.map jV) (V hlt)
         exact hmin_lex ys hlen_ys ⟨s0,hs0,htr_ys⟩ hlex
   have hreach':yo bop uop (pfx++[(u2,z2)]) s0 s_next:=
     zD hreach ⟨s_next,hst2,rfl⟩
   have heq':(pfx++[(u2,z2)])++sfx=full_zs:=by simpa [xq] using heq_full
   have hlast':((pfx++[(u2,z2)]).map jV).getLastD 0=z2:=by simp
   have htb':yx (pfx++[(u2,z2)])+(t_rem - u2.toNat)<=t_tot:=by
     rw [vW]; simp only [yx,Nat.add_zero]
     cases u2 with
     | false=>simp at*; omega
     | true=>have:=hu2_t rfl; simp at*; omega
   have htl_por:=ih (pfx++[(u2,z2)]) (t_rem - u2.toNat) s_next heq' hlen htb' hreach' htr_tl
   rw [hlast'] at htl_por
   cases u2 with
   | false=>exact ⟨s_next,hpor2,by simpa using htl_por⟩
   | true=>exact ⟨hu2_t rfl,s_next,hpor2,by simpa using htl_por⟩
theorem qq {k t:ℕ} {av0:F0 ℕ} (h:yi bop uop goal k t av0):
   ∃ zs:L0 (B0 × ℕ),zs.length<=k∧∃ s⊆av0,yI bop uop goal 0 zs t s:=by
 classical
 obtain ⟨zs0,hle0,s0,hs0,htr0⟩:=vT h
 have hex:∃ n:ℕ,∃ zs:L0 (B0 × ℕ),zs.length=n∧∃ s⊆av0,xT bop uop goal zs t s:=
   ⟨zs0.length,zs0,rfl,s0,hs0,htr0⟩
 let n:=Nat.find hex
 have hn_le:n<=k:=le_trans (Nat.find_min' hex ⟨zs0,rfl,s0,hs0,htr0⟩) hle0
 have hn_spec:∃ xs:L0 ℕ,xs.length=n∧
     ∃ zs:L0 (B0 × ℕ),zs.map jV=xs∧∃ s⊆av0,xT bop uop goal zs t s:=by
   obtain ⟨zs,hlen,s,hs,htr⟩:=Nat.find_spec hex
   exact ⟨zs.map jV,by simp [hlen,n],zs,rfl,s,hs,htr⟩
 have hmin_len:∀ zs,zs.length < n->∀ s⊆av0,¬ xT bop uop goal zs t s:=
   fun zs hlt s hs htr=>Nat.find_min hex hlt ⟨zs,rfl,s,hs,htr⟩
 obtain ⟨xs,_,⟨zs,hmap,s,hs,htr⟩,hlex_min⟩:=
   ql n (fun xs=>∃ zs:L0 (B0 × ℕ),zs.map jV=xs∧∃ s⊆av0,xT bop uop goal zs t s) hn_spec
 have hzs_len:zs.length=n:=by
   have:=congrArg List.length hmap; simp only [jm] at this; omega
 have hmin_lex:∀ ys,ys.length=n->(∃ s'⊆av0,xT bop uop goal ys t s')->
     ¬ vN (ys.map jV) (zs.map jV):=by
   intro ys hyl hpy
   rw [hmap]
   exact hlex_min (ys.map jV) (by simp [hyl]) ⟨ys,rfl,hpy⟩
 refine ⟨zs,hzs_len ▸ hn_le,s,hs,?_⟩
 have zh:=zB hs hmin_len hmin_lex zs [] t s rfl hzs_len (by simp [yx]) rfl htr
 simpa using zh
end PorT
section PackedAndPerm
def aM (hi lo:ℕ):ℕ:=I (Nat.shiftLeft hi 60) lo
def ai (P:ℕ):ℕ:=js (Nat.shiftLeft 1 P) 1
lemma ak (P:ℕ):ai P=2^P - 1:=by
 unfold ai; change (1 <<< P) - 1=2^P - 1; rw [Nat.shiftLeft_eq,Nat.one_mul]
def xW:ℕ->ℕ
 | 0=>0
 | L+1=>32+64*xW L
def yK (K:ℕ):L0 (ℕ × ℕ)->ℕ
 | []=>0
 | (_,lb)::xR=>(32+K - lb)+64*yK K xR
def xO (x l:ℕ):ℕ:=(x >>> (6*l))&&&63
lemma ve (x l:ℕ):xO x l=(x / 64^l) % 64:=by
 unfold xO
 have h63:(63:ℕ)=2^6 - 1:=by decide
 have h64:(64:ℕ)^l=2^(6*l):=by
   have:(64:ℕ)=2^6:=by decide
   rw [this,← Nat.pow_mul]
 rw [Nat.shiftRight_eq_div_pow,h63,Nat.and_two_pow_sub_one_eq_mod,h64]
lemma yv (x:ℕ):xO x 0=x % 64:=by rw [ve]; simp
lemma yy (x l:ℕ):xO x (l+1)=xO (x / 64) l:=by
 rw [ve,ve,Nat.div_div_eq_div_mul,jM,jL]
lemma aB (x l:ℕ):xO x l < 64:=by
 rw [ve]; exact Nat.mod_lt _ (by decide)
lemma qJ {x L l:ℕ} (hx:x < 64^L) (hl:L<=l):xO x l=0:=by
 rw [ve]
 have hle:64^L<=64^l:=Nat.pow_le_pow_right (by decide) hl
 rw [Nat.div_eq_of_lt (lt_of_lt_of_le hx hle)]
lemma yH (x y l:ℕ):xO (x&&&y) l=xO x l&&&xO y l:=by
 unfold xO
 apply X; intro r
 simp only [jy,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma vi (x y l:ℕ):xO (x|||y) l=xO x l|||xO y l:=by
 unfold xO
 apply X; intro r
 simp only [jy,jz,Nat.testBit_shiftRight]
 cases x.testBit (6*l+r)<;>cases y.testBit (6*l+r)<;>cases (63:ℕ).testBit r<;>rfl
lemma vr:∀ (L x y:ℕ),x < 64^L->y < 64^L->
   (∀ l < L,xO x l+xO y l < 64)->
   x+y < 64^L∧∀ l < L,xO (x+y) l=xO x l+xO y l:=by
 intro L; induction L with
 | zero=>
   intro x y hx hy _
   have hx0:x=0:=by simp at hx; omega
   have hy0:y=0:=by simp at hy; omega
   subst hx0 hy0; exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih=>
   intro x y hx hy hsum
   have hx':x / 64 < 64^L:=jS (by simpa [jM,jL] using hx)
   have hy':y / 64 < 64^L:=jS (by simpa [jM,jL] using hy)
   have h0:x % 64+y % 64 < 64:=by simpa [yv] using hsum 0 (xA L)
   have htail:∀ l < L,xO (x / 64) l+xO (y / 64) l < 64:=fun l hl=>by
     simpa [yy] using hsum (l+1) (xw hl)
   obtain ⟨hlt',hl_eq⟩:=ih (x / 64) (y / 64) hx' hy' htail
   have hdiv:(x+y) / 64=x / 64+y / 64:=by omega
   have hmod:(x+y) % 64=x % 64+y % 64:=by omega
   refine ⟨?_,fun l hl=>?_⟩
   · have:64^(L+1)=64*64^L:=by rw [jM,jL]
     omega
   · cases l with
     | zero=>rw [yv,yv,yv,hmod]
     | succ l=>rw [yy,yy,yy,hdiv]; exact hl_eq l (jN hl)
lemma xX:∀ (L x y:ℕ),x < 64^L->y < 64^L->
   (∀ l < L,xO y l<=xO x l)->
   x - y < 64^L∧∀ l < L,xO (x - y) l=xO x l - xO y l:=by
 intro L; induction L with
 | zero=>
   intro x y hx hy _
   have hx0:x=0:=by simp at hx; omega
   have hy0:y=0:=by simp at hy; omega
   subst hx0 hy0; exact ⟨by decide,fun l hl=>by omega⟩
 | succ L ih=>
   intro x y hx hy hle
   have hx':x / 64 < 64^L:=jS (by simpa [jM,jL] using hx)
   have hy':y / 64 < 64^L:=jS (by simpa [jM,jL] using hy)
   have h0:y % 64<=x % 64:=by simpa [yv] using hle 0 (xA L)
   have htail:∀ l < L,xO (y / 64) l<=xO (x / 64) l:=fun l hl=>by
     simpa [yy] using hle (l+1) (xw hl)
   obtain ⟨hlt',hl_eq⟩:=ih (x / 64) (y / 64) hx' hy' htail
   have hge_div:y / 64<=x / 64:=by
     by_contra hlt
     have hgt:x / 64 < y / 64:=Nat.lt_of_not_le hlt
     have:∀ (k a b:ℕ),a < 64^k->b < 64^k->(∀ l < k,xO b l<=xO a l)->b<=a:=by
       intro k; induction k with
       | zero=>intro a b ha hb _; simp at ha hb; omega
       | succ k ihk=>
         intro a b ha hb h
         have ha':a / 64 < 64^k:=jS (by simpa [jM,jL] using ha)
         have hb':b / 64 < 64^k:=jS (by simpa [jM,jL] using hb)
         have hhd:b % 64<=a % 64:=by simpa [yv] using h 0 (xA k)
         have htl:=ihk (a / 64) (b / 64) ha' hb' (fun l hl=>by simpa [yy] using h (l+1) (xw hl))
         omega
     exact absurd (this L (x / 64) (y / 64) hx' hy' htail) (Nat.not_le_of_gt hgt)
   have hdiv:(x - y) / 64=x / 64 - y / 64:=by omega
   have hmod:(x - y) % 64=x % 64 - y % 64:=by omega
   refine ⟨lt_of_le_of_lt (Nat.sub_le x y) hx,fun l hl=>?_⟩
   cases l with
   | zero=>rw [yv,yv,yv,hmod]
   | succ l=>rw [yy,yy,yy,hdiv]; exact hl_eq l (jN hl)
lemma al (L:ℕ):xW L < 64^L:=by
 induction L with
 | zero=>decide
 | succ L ih=>unfold xW; rw [jM,jL]; omega
lemma qN (L l:ℕ) (hl:l < L):xO (xW L) l=32:=by
 induction L generalizing l with
 | zero=>omega
 | succ L ih=>
   unfold xW
   cases l with
   | zero=>rw [yv]; omega
   | succ l=>
     rw [yy]
     have hdiv:(32+64*xW L) / 64=xW L:=by omega
     rw [hdiv]; exact ih l (jN hl)
lemma yA:∀ (L x:ℕ),x < 64^L->
   (x&&&xW L=xW L↔∀ l < L,32<=xO x l):=by
 intro L; induction L with
 | zero=>
   intro x hx
   have hx0:x=0:=by simp at hx; omega
   subst hx0; simp [xW]
 | succ L ih=>
   intro x hx
   have hx':x / 64 < 64^L:=jS (by simpa [jM,jL] using hx)
   have hsplit:∀ a b:ℕ,(a&&&b=b)↔(a % 64&&&b % 64=b % 64∧(a / 64)&&&(b / 64)=b / 64):=by
     intro a b
     constructor
     · intro h; constructor
       · apply X; intro r
         have h64:(64:ℕ)=2^6:=by decide
         rw [jy,h64,xf,xf]
         by_cases hr:r < 6
         · simp only [hr,decide_true,Bool.true_and]; rw [← jy,h]
         · simp [hr]
       · apply X; intro r
         have h64:(64:ℕ)=2^6:=by decide
         rw [jy,h64,xe,xe,← jy,h]
     · rintro ⟨hlo,hhi⟩
       apply X; intro r
       by_cases hr:r < 6
       · have h64:(64:ℕ)=2^6:=by decide
         have h1:=congrArg (fun n=>n.testBit r) hlo
         rw [jy,h64,xf,xf] at h1
         simp only [hr,decide_true,Bool.true_and] at h1
         rw [jy]; exact h1
       · have h64:(64:ℕ)=2^6:=by decide
         have hr':r=(r - 6)+6:=by omega
         have h1:=congrArg (fun n=>n.testBit (r - 6)) hhi
         rw [jy,h64,xe,xe] at h1
         rw [hr',jy]; exact h1
   rw [hsplit]
   unfold xW
   have hm:(32+64*xW L) % 64=32:=by omega
   have hd:(32+64*xW L) / 64=xW L:=by omega
   rw [hm,hd,ih (x / 64) hx']
   have hbit32:∀ v < 64,(v&&&32=32↔32<=v):=by decide
   rw [hbit32 (x % 64) (Nat.mod_lt x (by decide))]
   constructor
   · rintro ⟨h0,htl⟩ l hl
     cases l with
     | zero=>rw [yv]; exact h0
     | succ l=>rw [yy]; exact htl l (jN hl)
   · intro h; exact ⟨by simpa [yv] using h 0 (xA L),
       fun l hl=>by simpa [yy] using h (l+1) (xw hl)⟩
lemma yD {x y L:ℕ} (hx:x < 64^L):x&&&y < 64^L:=
 lt_of_le_of_lt Nat.and_le_left hx
lemma yN {x y L:ℕ} (hx:x < 64^L) (hy:y < 64^L):x|||y < 64^L:=by
 have h64:(64:ℕ)^L=2^(6*L):=by
   have:(64:ℕ)=2^6:=by decide
   rw [this,← Nat.pow_mul]
 rw [h64] at hx hy ⊢
 exact Nat.or_lt_two_pow hx hy
lemma qh {u v:ℕ} (hu:u<=1) (hv:v<=1):(u|||v)<=1∧((u|||v)=1->u=1∨v=1):=by
 rcases (by omega:u=0∨u=1) with rfl | rfl<;>rcases (by omega:v=0∨v=1) with rfl | rfl<;>decide
lemma zN {u v:ℕ} (hu:u<=1) (hv:v<=1):(u&&&v)<=1∧((u&&&v)=1->u=1∧v=1):=by
 rcases (by omega:u=0∨u=1) with rfl | rfl<;>rcases (by omega:v=0∨v=1) with rfl | rfl<;>decide
lemma qs {x y:ℕ} (hx:x<=1) (hy:y<=1):
   (x=0∧y=0->(x&&&y)=0∧x+y=0)∧
   (x=1∨y=1->x+y=(x&&&y)+1):=by
 rcases (by omega:x=0∨x=1) with rfl | rfl<;>rcases (by omega:y=0∨y=1) with rfl | rfl<;>decide
lemma zO {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1):
   ((aa|||ab)&&&(ba|||bb))<=((aa|||ba)|||(ab&&&bb)):=by
 rcases (by omega:aa=0∨aa=1) with rfl | rfl<;>rcases (by omega:ab=0∨ab=1) with rfl | rfl<;>
 rcases (by omega:ba=0∨ba=1) with rfl | rfl<;>rcases (by omega:bb=0∨bb=1) with rfl | rfl<;>decide
lemma qz {aa ab ba bb:ℕ} (h1:aa<=1) (h2:ab<=1) (h3:ba<=1) (h4:bb<=1):
   ((aa|||ab)&&&(ba|||bb))<=((aa&&&ba)|||(ab|||bb)):=by
 rcases (by omega:aa=0∨aa=1) with rfl | rfl<;>rcases (by omega:ab=0∨ab=1) with rfl | rfl<;>
 rcases (by omega:ba=0∨ba=1) with rfl | rfl<;>rcases (by omega:bb=0∨bb=1) with rfl | rfl<;>decide
lemma qt {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):
   ((u|||x)|||(v&&&y))<=1:=by
 rcases (by omega:u=0∨u=1) with rfl | rfl<;>rcases (by omega:v=0∨v=1) with rfl | rfl<;>
 rcases (by omega:x=0∨x=1) with rfl | rfl<;>rcases (by omega:y=0∨y=1) with rfl | rfl<;>decide
lemma qF {u v x y:ℕ} (h1:u<=1) (h2:v<=1) (h3:x<=1) (h4:y<=1):
   ((u&&&x)|||(v|||y))<=1:=by
 rcases (by omega:u=0∨u=1) with rfl | rfl<;>rcases (by omega:v=0∨v=1) with rfl | rfl<;>
 rcases (by omega:x=0∨x=1) with rfl | rfl<;>rcases (by omega:y=0∨y=1) with rfl | rfl<;>decide
lemma zv (K:ℕ) (xL:L0 (ℕ × ℕ))
   (hK:K<=15) (hLb:∀ p∈xL,1<=p.2∧p.2<=31):
   yK K xL < 64^xL.length∧
   ∀ l < xL.length,xO (yK K xL) l=32+K - (xL.getD l (0,0)).2:=by
 induction xL with
 | nil=>exact ⟨by simp [yK],fun l hl=>by simp at hl⟩
 | cons p xR ih=>
   have hp:=hLb p (by simp)
   obtain ⟨hlt,hl_eq⟩:=ih (fun q hq=>hLb q (jK _ hq))
   have hval:32+K - p.2 < 64:=by omega
   unfold yK
   refine ⟨?_,fun l hl=>?_⟩
   · simp only [ja,jM,jL]; omega
   · cases l with
     | zero=>rw [yv]; simp only [xt]; omega
     | succ l=>
       rw [yy]
       have hdiv:((32+K - p.2)+64*yK K xR) / 64=yK K xR:=by omega
       rw [hdiv]; simpa [xr] using hl_eq l (jN hl)
def vg (i j k:ℕ):ℕ:=
 if k=i then j else if k=j then i else k
lemma qA (i j k:ℕ):vg i j (vg i j k)=k:=by
 unfold vg
 by_cases h1:k=i
 · subst k; by_cases h2:j=i<;>simp [h2]
 · by_cases h2:k=j
   · subst k; simp [h1]
   · simp [h1,h2]
def yL (i j w:ℕ):ℕ:=
 if w.testBit i=w.testBit j then w else w^^^((2^i)|||(2^j))
theorem qj (i j w k:ℕ):
   (yL i j w).testBit k=w.testBit (vg i j k):=by
 by_cases eqij:i=j
 · subst j; unfold yL vg; split_ifs<;>simp_all
 by_cases ki:k=i
 · subst k; simp only [vg,↓reduceIte]
   by_cases h:w.testBit i=w.testBit j
   · simp only [yL,h,↓reduceIte]
   · simp only [yL,h,↓reduceIte,jf,jz,
       Nat.testBit_two_pow_self,Bool.true_or]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 by_cases kj:k=j
 · subst k; simp only [vg,ki,↓reduceIte]
   by_cases h:w.testBit i=w.testBit j
   · simp only [yL,h,↓reduceIte]
   · simp only [yL,h,↓reduceIte,jf,jz,
       Nat.testBit_two_pow_self,Bool.or_true]
     cases a:w.testBit i<;>cases b:w.testBit j<;>simp_all
 · simp only [vg,ki,kj,↓reduceIte]
   unfold yL; split
   · rfl
   · simp [jf,
       Nat.testBit_two_pow_of_ne (Ne.symm ki),Nat.testBit_two_pow_of_ne (Ne.symm kj)]
def permGateWord:L0 (ℕ × ℕ)->ℕ->ℕ
 | [],w=>w
 | (i,j)::xs,w=>yL i j (permGateWord xs w)
def qf:L0 (ℕ × ℕ)->ℕ->ℕ
 | [],k=>k
 | (i,j)::xs,k=>qf xs (vg i j k)
def vQ:L0 (ℕ × ℕ)->ℕ->ℕ
 | [],k=>k
 | (i,j)::xs,k=>vg i j (vQ xs k)
lemma zM (xs:L0 (ℕ × ℕ)):∀ k,qf xs (vQ xs k)=k:=by
 induction xs with
 | nil=>intro k; rfl
 | cons p xs ih=>rcases p with ⟨i,j⟩; intro k; simp [qf,vQ,qA,ih]
theorem yE (xs:L0 (ℕ × ℕ)) (w k:ℕ):
   (permGateWord xs w).testBit k=w.testBit (qf xs k):=by
 induction xs generalizing k with
 | nil=>rfl
 | cons p tail ih=>rcases p with ⟨i,j⟩; exact (qj i j _ k).trans (ih _)
theorem zU (xs:L0 (ℕ × ℕ)):Function.Injective (permGateWord xs):=by
 intro x y eq
 apply X; intro k
 have hk:=congrArg (fun z:ℕ=>z.testBit (vQ xs k)) eq
 rw [yE,yE,zM] at hk
 exact hk
theorem zT (xs:L0 (ℕ × ℕ)) (a b:ℕ):
   permGateWord xs (a&&&b)=permGateWord xs a&&&permGateWord xs b:=by
 apply X; intro j; simp only [yE,jy]
theorem qd (xs:L0 (ℕ × ℕ)) (a b:ℕ):
   permGateWord xs (a|||b)=permGateWord xs a|||permGateWord xs b:=by
 apply X; intro j; simp only [yE,jz]
theorem zV (xs:L0 (ℕ × ℕ)) (a b:ℕ):
   permGateWord xs (a^^^b)=permGateWord xs a^^^permGateWord xs b:=by
 apply X; intro j; simp only [yE,jf]
theorem zL (xs:L0 (ℕ × ℕ)):permGateWord xs 0=0:=by
 apply X; intro j; simp [yE]
def yl (M a b:ℕ):F0 ℕ:=({a&&&b,a|||b}:F0 ℕ).filter (fun z=>z≠0∧z≠M)
def yR (M a:ℕ):F0 ℕ:=({M^^^a}:F0 ℕ).filter (fun z=>z≠0∧z≠M)
theorem zm (xs:L0 (ℕ × ℕ)) (m g k t:ℕ) (s:F0 ℕ):
   yi (yl m) (yR m) g k t s->
   yi (yl (permGateWord xs m)) (yR (permGateWord xs m))
     (permGateWord xs g) k t (s.image (permGateWord xs)):=by
 let f:=permGateWord xs
 have fi:Function.Injective f:=zU xs
 have z0:f 0=0:=zL xs
 have proper {x:ℕ} (hn:x≠0∧x≠m):f x≠0∧f x≠f m:=
   ⟨fun eq=>hn.1 (fi (eq.trans z0.symm)),fun eq=>hn.2 (fi eq)⟩
 induction k generalizing t s with
 | zero=>intro h; exact xd f h
 | succ k ih=>
   rintro (skip | ⟨a,ha,b,hb,ne,z,hz,ym⟩ | ⟨ht,a,ha,z,hz,ym⟩)
   · exact V (ih t s skip)
   · obtain ⟨member,pr⟩:=Y.mp hz
     refine G (V ⟨f a,xd f ha,f b,xd f hb,
       fun e=>ne (fi e),f z,Y.mpr ⟨?_,proper pr⟩,?_⟩)
     · rcases H.mp member with rfl | h
       · exact H.mpr (V (zT xs a b))
       · rcases N.mp h with rfl
         exact H.mpr (G (N.mpr (qd xs a b)))
     · simpa only [Finset.image_insert] using ih t _ ym
   · obtain ⟨member,pr⟩:=Y.mp hz
     refine G (G ⟨ht,f a,xd f ha,f z,
       Y.mpr ⟨?_,proper pr⟩,?_⟩)
     · rcases N.mp member with rfl
       exact N.mpr (zV xs m a)
     · simpa only [Finset.image_insert] using ih (t - 1) _ ym
theorem vK (xs:L0 (ℕ × ℕ)) (xM:ℕ) (avM:ℕ->F0 ℕ)
   {src dst k t:ℕ}
   (maskOK:permGateWord xs dst=src)
   (goalOK:permGateWord xs (xM&&&dst)=xM&&&src)
   (inputsOK:(avM dst).image (permGateWord xs)=avM src)
   (lower:¬ yi (yl src) (yR src) (xM&&&src) k t (avM src)):
   ¬ yi (yl dst) (yR dst) (xM&&&dst) k t (avM dst):=by
 intro witness
 have transferred:=zm xs dst (xM&&&dst) k t (avM dst) witness
 rw [maskOK,goalOK,inputsOK] at transferred
 exact lower transferred
def inAvailM (M:ℕ) (av:F0 ℕ) (x:ℕ):Prop:=x=0∨x=M∨x∈av
lemma zP (M a b:ℕ):yl M a b=yl M b a:=by
 simp [yl,jr,jn,xu]
lemma yq (M a b:ℕ):(a&&&b)&&&M=(a&&&M)&&&(b&&&M):=by
 apply X; intro r; simp only [jy]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma yk (M a b:ℕ):(a|||b)&&&M=(a&&&M)|||(b&&&M):=by
 apply X; intro r; simp only [jy,jz]
 cases a.testBit r<;>cases b.testBit r<;>cases M.testBit r<;>rfl
lemma vc {M M':ℕ} (hsub:M'&&&M=M') (a:ℕ):(M^^^a)&&&M'=M'^^^(a&&&M'):=by
 apply X; intro r
 have hm:=congrArg (fun n=>n.testBit r) hsub
 simp only [jy,jf] at hm ⊢
 revert hm; cases M'.testBit r<;>cases M.testBit r<;>cases a.testBit r<;>simp
lemma yJ {M x:ℕ} (h:x&&&M=x):x|||M=M:=by
 apply X; intro r
 have hm:=congrArg (fun n=>n.testBit r) h
 simp only [jy,jz] at hm ⊢
 revert hm; cases x.testBit r<;>cases M.testBit r<;>simp
lemma vD {M M':ℕ} (av:F0 ℕ) {a b z:ℕ}
   (ha:inAvailM M' av (a&&&M')) (hb:inAvailM M' av (b&&&M'))
   (hz:z∈yl M a b):
   inAvailM M' av (z&&&M')∨
   (∃ a'∈av,∃ b'∈av,a'≠b'∧(z&&&M')∈yl M' a' b'):=by
 simp only [yl,Y,H,N] at hz
 by_cases h0:z&&&M'=0
 · exact V (V h0)
 · by_cases h1:z&&&M'=M'
   · exact V (G (V h1))
   · rcases hz.1 with rfl | rfl
     · rw [yq] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       · simp [ha0] at h0
       · left; rw [ha1,jr,yq]; simpa [jB] using hb
       · rcases hb with hb0 | hb1 | hbm
         · simp [hb0] at h0
         · left; rw [hb1,jF,jB]; exact G (G ham)
         · by_cases he:a&&&M'=b&&&M'
           · left; rw [he,jB]; exact G (G hbm)
           · exact G ⟨a&&&M',ham,b&&&M',hbm,he,
               Y.mpr ⟨by simp,h0,h1⟩⟩
     · rw [yk] at h0 h1 ⊢
       rcases ha with ha0 | ha1 | ham
       · left; rw [ha0,xF]; exact hb
       · rw [ha1,jn,yJ (by rw [jF,jB])] at h1
         exact absurd rfl h1
       · rcases hb with hb0 | hb1 | hbm
         · left; rw [hb0,xp]; exact G (G ham)
         · rw [hb1,yJ (by rw [jF,jB])] at h1
           exact absurd rfl h1
         · by_cases he:a&&&M'=b&&&M'
           · left; rw [he,Nat.or_self]; exact G (G hbm)
           · exact G ⟨a&&&M',ham,b&&&M',hbm,he,
               Y.mpr ⟨by simp,h0,h1⟩⟩
lemma vE {M M':ℕ} (hsub:M'&&&M=M') (av:F0 ℕ) {a z:ℕ}
   (ha:inAvailM M' av (a&&&M')) (hz:z∈yR M a):
   inAvailM M' av (z&&&M')∨(∃ a'∈av,(z&&&M')∈yR M' a'):=by
 simp only [yR,Y,N] at hz
 rcases hz with ⟨rfl,_⟩
 rw [vc hsub]
 rcases ha with ha0 | ha1 | ham
 · left; right; left; simp [ha0]
 · left; left; simp [ha1]
 · by_cases h0:M'^^^(a&&&M')=0
   · exact V (V h0)
   · by_cases h1:M'^^^(a&&&M')=M'
     · exact V (G (V h1))
     · exact G ⟨a&&&M',ham,Y.mpr ⟨jO _,h0,h1⟩⟩
def xU (M' w:ℕ):B0:=decide (w&&&M'=0∨w&&&M'=M')
lemma yf (M' w:ℕ):xU M' w=true↔(w&&&M'=0∨w&&&M'=M'):=by
 unfold xU; simp
theorem vO {M M' xK:ℕ} (hsub:M'&&&M=M')
   (ht0:xK&&&M'≠0) (ht1:xK&&&M'≠M'):
   ∀ (zs:L0 (B0 × ℕ)) (t:ℕ) (s:F0 ℕ) (av:F0 ℕ),
     xT (yl M) (yR M) xK zs t s->
     (∀ w∈s,inAvailM M' av (w&&&M'))->
     ∃ m,m+(s.filter (fun w=>xU M' w=true)).card<=zs.length∧
       yi (yl M') (yR M') (xK&&&M') m t av:=by
 intro zs; induction zs with
 | nil=>
   intro t s av htr yw
   change s={xK} at htr; subst htr
   have hnf:xU M' xK=false:=by
     cases h:xU M' xK
     · rfl
     · rcases (yf M' xK).mp h with h0 | h1
       · exact absurd h0 ht0
       · exact absurd h1 ht1
   have hfc:({xK}:F0 ℕ).filter (fun w=>xU M' w=true)=∅:=by
     ext x; simp only [Y,N,Finset.notMem_empty,iff_false,not_and]
     rintro rfl; simp [hnf]
   refine ⟨0,by simp [hfc],?_⟩
   rcases yw xK (jO _) with h0 | h1 | hm
   · exact absurd h0 ht0
   · exact absurd h1 ht1
   · exact hm
 | cons p zs ih=>
   rcases p with ⟨vh,z⟩
   intro t s av htr yw
   cases vh with
   | false=>
     rcases htr with ⟨s',⟨A,xR,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have hinv_rest:∀ w∈xR,inAvailM M' av (w&&&M'):=fun w hw=>
       yw w (hs ▸ jj _ hw)
     have ha_mem:a∈s:=hs ▸ jx _ (by simp)
     have hb_mem:b∈s:=hs ▸ jx _ (by simp)
     have ha_inv:=yw a ha_mem
     have hb_inv:=yw b hb_mem
     have hcard_s:(s.filter (fun w=>xU M' w=true)).card<=
         (xR.filter (fun w=>xU M' w=true)).card+
         (if xU M' a=true then 1 else 0)+(if xU M' b=true then 1 else 0):=by
       rw [hs,Finset.filter_union]
       have hu:=jC (({a,b}:F0 ℕ).filter (fun w=>xU M' w=true))
         (xR.filter (fun w=>xU M' w=true))
       have hpair:(({a,b}:F0 ℕ).filter (fun w=>xU M' w=true)).card<=
           (if xU M' a=true then 1 else 0)+(if xU M' b=true then 1 else 0):=by
         rw [xl,Finset.filter_singleton]
         split_ifs
         · exact le_trans (jG _ _) (by simp)
         · simp
         · simp
         · simp
       omega
     have hcard_s':((insert z xR).filter (fun w=>xU M' w=true)).card=
         (xR.filter (fun w=>xU M' w=true)).card+(if xU M' z=true then 1 else 0):=by
       rw [xl]
       split_ifs with hf
       · rw [O (fun hm=>hzr (Y.mp hm).1)]
       · simp
     have hboth_flat:xU M' a=true->xU M' b=true->xU M' z=true:=by
       intro hfa hfb
       rw [yf] at hfa hfb ⊢
       simp only [yl,Y,H,N] at hz
       rcases hz.1 with rfl | rfl
       · rw [yq]; rcases hfa with h1 | h1<;>rcases hfb with h2 | h2<;>simp [h1,h2]
       · rw [yk]; rcases hfa with h1 | h1<;>rcases hfb with h2 | h2<;>simp [h1,h2]
     by_cases htriv:xU M' a=true∨xU M' b=true∨xU M' z=true
     · have hz_in:inAvailM M' av (z&&&M'):=by
         rcases htriv with hfa | hfb | hfz
         · rcases (yf M' a).mp hfa with h0 | h1
           · simp only [yl,Y,H,N] at hz
             rcases hz.1 with rfl | rfl
             · rw [yq,h0]; left; simp
             · rw [yk,h0,xF]; exact hb_inv
           · simp only [yl,Y,H,N] at hz
             rcases hz.1 with rfl | rfl
             · rw [yq,h1,jr,jF,jB]; exact hb_inv
             · rw [yk,h1,jn,yJ (by rw [jF,jB])]; right; left; rfl
         · rcases (yf M' b).mp hfb with h0 | h1
           · simp only [yl,Y,H,N] at hz
             rcases hz.1 with rfl | rfl
             · rw [yq,h0]; left; simp
             · rw [yk,h0,xp]; exact ha_inv
           · simp only [yl,Y,H,N] at hz
             rcases hz.1 with rfl | rfl
             · rw [yq,h1,jF,jB]; exact ha_inv
             · rw [yk,h1,yJ (by rw [jF,jB])]; right; left; rfl
         · rcases (yf M' z).mp hfz with h0 | h1
           · exact V h0
           · exact G (V h1)
       have hinv':∀ w∈insert z xR,inAvailM M' av (w&&&M'):=fun w hw=>
         (H.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
       obtain ⟨m',hm',hb'⟩:=ih t (insert z xR) av htl hinv'
       refine ⟨m',?_,hb'⟩
       simp only [ja]
       cases hfa:xU M' a<;>cases hfb:xU M' b
       · simp only [hfa,hfb,J,↓reduceIte] at hcard_s hcard_s'; omega
       · simp only [hfa,hfb,J,↓reduceIte] at hcard_s hcard_s'; omega
       · simp only [hfa,hfb,J,↓reduceIte] at hcard_s hcard_s'; omega
       · have hfz:=hboth_flat hfa hfb
         simp only [hfa,hfb,hfz,↓reduceIte] at hcard_s hcard_s'; omega
     · push Not at htriv
       obtain ⟨hfa,hfb,hfz⟩:=htriv
       have hfa':xU M' a=false:=xz.mpr hfa
       have hfb':xU M' b=false:=xz.mpr hfb
       have hfz':xU M' z=false:=xz.mpr hfz
       simp only [hfa',hfb',hfz',J,↓reduceIte,Nat.add_zero] at hcard_s hcard_s'
       rcases vD av ha_inv hb_inv hz with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
       · have hinv':∀ w∈insert z xR,inAvailM M' av (w&&&M'):=fun w hw=>
           (H.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
         obtain ⟨m',hm',hbm'⟩:=ih t (insert z xR) av htl hinv'
         exact ⟨m',by simp only [ja]; omega,hbm'⟩
       · have hinv':∀ w∈insert z xR,inAvailM M' (insert (z&&&M') av) (w&&&M'):=by
           intro w hw; rcases H.mp hw with rfl | hw'
           · exact G (G (jl _ _))
           · rcases hinv_rest w hw' with h0 | h1 | hm
             · exact V h0
             · exact G (V h1)
             · exact G (G (jp hm))
         obtain ⟨m',hm',hbm'⟩:=ih t (insert z xR) (insert (z&&&M') av) htl hinv'
         exact ⟨m'+1,by simp only [ja]; omega,
           G (V ⟨a',ha',b',hb',hab',z&&&M',hz',hbm'⟩)⟩
   | true=>
     rcases htr with ⟨ht,s',⟨A,xR,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have hinv_rest:∀ w∈xR,inAvailM M' av (w&&&M'):=fun w hw=>
       yw w (hs ▸ jj _ hw)
     have ha_mem:a∈s:=hs ▸ jx _ (by simp)
     have ha_inv:=yw a ha_mem
     have hzeq:z=M^^^a:=N.mp (Y.mp hz).1
     have hflat_eq:xU M' z=xU M' a:=by
       rw [hzeq,Bool.eq_iff_iff,yf,yf,vc hsub]
       constructor
       · rintro (h0 | h1)
         · right; have:=congrArg (M'^^^·) h0; simpa [← xo] using this
         · left; have:=congrArg (M'^^^·) h1; simpa [← xo] using this
       · rintro (h0 | h1)
         · right; simp [h0]
         · left; simp [h1]
     have hcard_s:(s.filter (fun w=>xU M' w=true)).card<=
         (xR.filter (fun w=>xU M' w=true)).card+(if xU M' a=true then 1 else 0):=by
       rw [hs,Finset.filter_union,Finset.filter_singleton]
       have hu:=jC (if xU M' a=true then {a} else ∅)
         (xR.filter (fun w=>xU M' w=true))
       split_ifs at hu ⊢<;>simp only [jk,Finset.card_empty] at hu<;>omega
     have hcard_s':((insert z xR).filter (fun w=>xU M' w=true)).card=
         (xR.filter (fun w=>xU M' w=true)).card+(if xU M' a=true then 1 else 0):=by
       rw [xl,hflat_eq]
       split_ifs with hf
       · rw [O (fun hm=>hzr (Y.mp hm).1)]
       · simp
     by_cases hfa:xU M' a=true
     · have hz_in:inAvailM M' av (z&&&M'):=by
         rcases (yf M' z).mp (hflat_eq ▸ hfa) with h0 | h1
         · exact V h0
         · exact G (V h1)
       have hinv':∀ w∈insert z xR,inAvailM M' av (w&&&M'):=fun w hw=>
         (H.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
       obtain ⟨m',hm',hb'⟩:=ih (t - 1) (insert z xR) av htl hinv'
       exact ⟨m',by simp only [ja]; omega,buildT_mono_t hb' (by omega)⟩
     · rcases vE hsub av ha_inv hz with hz_in | ⟨a',ha',hz'⟩
       · have hinv':∀ w∈insert z xR,inAvailM M' av (w&&&M'):=fun w hw=>
           (H.mp hw).elim (fun he=>he ▸ hz_in) (hinv_rest w)
         obtain ⟨m',hm',hb'⟩:=ih (t - 1) (insert z xR) av htl hinv'
         exact ⟨m',by simp only [ja]; omega,buildT_mono_t hb' (by omega)⟩
       · have hinv':∀ w∈insert z xR,inAvailM M' (insert (z&&&M') av) (w&&&M'):=by
           intro w hw; rcases H.mp hw with rfl | hw'
           · exact G (G (jl _ _))
           · rcases hinv_rest w hw' with h0 | h1 | hm
             · exact V h0
             · exact G (V h1)
             · exact G (G (jp hm))
         obtain ⟨m',hm',hb'⟩:=ih (t - 1) (insert z xR) (insert (z&&&M') av) htl hinv'
         exact ⟨m'+1,by simp only [ja]; omega,
           G (G ⟨ht,a',ha',z&&&M',hz',hb'⟩)⟩
def enc:L0 B0->ℕ
 | []=>0
 | b::l=>b.toNat+2*enc l
theorem zq (l:L0 B0) (i:ℕ):(enc l).testBit i=l.getD i false:=by
 induction l generalizing i with
 | nil=>simp [enc]
 | cons b l ih=>
   cases i with
   | zero=>simp only [enc,Nat.testBit_zero,xt]; cases b<;>simp
   | succ i=>
     rw [Nat.testBit_add_one,xr,← ih i]
     congr 1; simp only [enc]; cases b
     · simp
     · simp; omega
def zS (xJ:L0 (ℕ × ℕ)) (w:ℕ):ℕ:=enc (xJ.map fun pq=>w.testBit pq.1)
def zQ (xJ:L0 (ℕ × ℕ)) (w:ℕ):ℕ:=enc (xJ.map fun pq=>w.testBit pq.2)
lemma zn {α:Type} (l:L0 α) (f:α->B0) (r:ℕ):
   (l.map f).getD r false=if h:r < l.length then f l[r] else false:=by
 simp only [jh,List.getElem?_map]
 by_cases h:r < l.length
 · simp [h]
 · simp [h]
lemma yh (xJ:L0 (ℕ × ℕ)) (w r:ℕ):
   (zS xJ w).testBit r=if h:r < xJ.length then w.testBit xJ[r].1 else false:=by
 rw [zS,zq,zn]
lemma yg (xJ:L0 (ℕ × ℕ)) (w r:ℕ):
   (zQ xJ w).testBit r=if h:r < xJ.length then w.testBit xJ[r].2 else false:=by
 rw [zQ,zq,zn]
lemma ag (xJ:L0 (ℕ × ℕ)) (a b:ℕ):zS xJ (a&&&b)=zS xJ a&&&zS xJ b:=by
 apply X; intro r; rw [jy,yh,yh,yh]
 split_ifs<;>simp
lemma aD (xJ:L0 (ℕ × ℕ)) (a b:ℕ):zS xJ (a|||b)=zS xJ a|||zS xJ b:=by
 apply X; intro r; rw [jz,yh,yh,yh]
 split_ifs<;>simp
lemma ae (xJ:L0 (ℕ × ℕ)) (a b:ℕ):zQ xJ (a&&&b)=zQ xJ a&&&zQ xJ b:=by
 apply X; intro r; rw [jy,yg,yg,yg]
 split_ifs<;>simp
lemma aA (xJ:L0 (ℕ × ℕ)) (a b:ℕ):zQ xJ (a|||b)=zQ xJ a|||zQ xJ b:=by
 apply X; intro r; rw [jz,yg,yg,yg]
 split_ifs<;>simp
lemma ah {M:ℕ} {xJ:L0 (ℕ × ℕ)} (hM:∀ pq∈xJ,M.testBit pq.1=true) (a:ℕ):
   zS xJ (M^^^a)=(2^xJ.length - 1)^^^zS xJ a:=by
 apply X; intro r
 rw [jf,ji,yh,yh]
 by_cases hr:r < xJ.length
 · simp [hr,jf,hM _ (ju hr)]
 · simp [hr]
lemma af {M:ℕ} {xJ:L0 (ℕ × ℕ)} (hM:∀ pq∈xJ,M.testBit pq.2=true) (a:ℕ):
   zQ xJ (M^^^a)=(2^xJ.length - 1)^^^zQ xJ a:=by
 apply X; intro r
 rw [jf,ji,yg,yg]
 by_cases hr:r < xJ.length
 · simp [hr,jf,hM _ (ju hr)]
 · simp [hr]
def zf (M xK:ℕ) (cells:L0 ℕ):L0 (ℕ × ℕ):=
 (cells.filter fun b=>M.testBit b&&xK.testBit b).flatMap fun p=>
   (cells.filter fun b=>M.testBit b&&!xK.testBit b).map fun q=>(p,q)
lemma qB (M xK:ℕ) (cells:L0 ℕ):
   ∀ pq∈zf M xK cells,
     M.testBit pq.1=true∧xK.testBit pq.1=true∧
     M.testBit pq.2=true∧xK.testBit pq.2=false:=by
 intro pq hpq
 simp only [zf,List.mem_flatMap,jA,xg,xk,xh] at hpq
 rcases hpq with ⟨p,⟨_,hMp,htp⟩,q,⟨_,hMq,htq⟩,rfl⟩
 exact ⟨hMp,htp,hMq,htq⟩
end PackedAndPerm
section UnifiedFastEval
structure W where
 tt:ℕ
 lo:ℕ
 hi:ℕ
 s0:ℕ
 s1:ℕ
 a:ℕ
 b:ℕ
 c:ℕ
 deriving DecidableEq
structure St where
 ls:ℕ
 nt:B0
 pz:ℕ
 ws:L0 W
 deriving DecidableEq
def st (n:ℕ) (f:ℕ->B0):B0:=
 xI (motive:=fun _=>B0) (f 0) (fun m _=>f (jc m)) n
def stT {α:Type} (n:ℕ) (f:ℕ->α):α:=
 xI (motive:=fun _=>α) (f 0) (fun m _=>f (jc m)) n
def orB (x y:B0):B0:=Z (motive:=fun _=>B0) y true x
def qv (ls a b s:ℕ):B0:=
 Z (motive:=fun _=>B0)
   (Z (motive:=fun _=>B0)
     (Z (motive:=fun _=>B0)
       (Z (motive:=fun _=>B0) true false (jD s ls))
       true (F b ls))
     true (F a ls))
   true (F ls 0)
def zA (ls a s:ℕ):B0:=
 Z (motive:=fun _=>B0)
   (Z (motive:=fun _=>B0)
     (Z (motive:=fun _=>B0) true false (jD s ls))
     true (F a ls))
   true (F ls 0)
def yO (d:B0) (w:W):ℕ:=Z (motive:=fun _=>ℕ) w.s0 w.s1 d
def yj (d:B0) (ws:L0 W):ℕ:=
 jR (motive:=fun _=>ℕ) 0 (fun w _ ih=>I (yO d w) ih) ws
def vd (m60:ℕ) (ws:L0 W):ℕ->ℕ->B0:=
 jR (motive:=fun _=>ℕ->ℕ->B0)
   (fun r0 sA=>F (I r0 sA) m60)
   (fun w tl ih=>
     stT (U w.hi w.s1) (fun wA=>
     stT (yj true tl) (fun suf=>
     fun r0 sA=>
       Z (motive:=fun _=>B0)
         (st (I r0 w.s0) (fun r1=>
          st (I sA wA) (fun s1=>
            Z (motive:=fun _=>B0)
              (Z (motive:=fun _=>B0)
                (orB
                  (Z (motive:=fun _=>B0) false (ih r1 sA) (F (I (I r1 sA) suf) m60))
                  (Z (motive:=fun _=>B0) false (ih r0 s1) (F (I (I r0 s1) suf) m60)))
                (Z (motive:=fun _=>B0) false (ih r1 sA) (F (I (I r1 sA) suf) m60))
                (F s1 sA))
              (Z (motive:=fun _=>B0) false (ih r0 s1) (F (I (I r0 s1) suf) m60))
              (F r1 r0))))
         true (F (I r0 sA) m60))))
   ws
def vI (m60:ℕ) (ws:L0 W):B0:=
 Z (motive:=fun _=>B0) (vd m60 ws 0 0) true (F (yj false ws) m60)
def aJ (z:ℕ) (ws:L0 W):B0:=
 jR (motive:=fun _=>B0) false
   (fun x _ ih=>Z (motive:=fun _=>B0) ih true (F z x.tt)) ws
def yQ (xZ z:ℕ) (ws:L0 W):B0:=
 Z (motive:=fun _=>B0)
   (Z (motive:=fun _=>B0)
     (Z (motive:=fun _=>B0) true false (aJ z ws))
     false (F z xZ))
   false (F z 0)
def ao (xs acc:L0 W) (k:L0 W->B0):B0:=
 jR (motive:=fun _=>L0 W->B0) (fun acc=>k acc)
   (fun x _ ih acc=>ih (x::acc)) xs acc
def ze (xK:ℕ) (ws:L0 W):B0:=
 jR (motive:=fun _=>B0) false
   (fun a t _=>jR (motive:=fun _=>B0) (F a.tt xK) (fun _ _ _=>false) t) ws
def vb (nt:B0) (xK ngoal:ℕ) (ws:L0 W):B0:=
 jR (motive:=fun _=>B0) false
   (fun a t _=>jR (motive:=fun _=>B0)
     (orB (F a.tt xK) (Z (motive:=fun _=>B0) false (F a.tt ngoal) nt))
     (fun b t2 _=>jR (motive:=fun _=>B0)
       (orB (F (U a.tt b.tt) xK) (F (I a.tt b.tt) xK))
       (fun _ _ _=>false) t2)
     t)
   ws
def vm (nt:B0) (xZ xK ngoal:ℕ) (ws:L0 W):B0:=
 jR (motive:=fun _=>B0) false
   (fun a t _=>jR (motive:=fun _=>B0)
     (orB (F a.tt xK) (Z (motive:=fun _=>B0) false (F a.tt ngoal) nt))
     (fun b t2 _=>jR (motive:=fun _=>B0)
       (st (U a.tt b.tt) fun ab=>
        st (I a.tt b.tt) fun aob=>
          orB (F a.tt xK)
          (orB (F b.tt xK)
          (orB (F ab xK)
          (orB (F aob xK)
            (Z (motive:=fun _=>B0) false
              (orB (F ab ngoal)
              (orB (F aob ngoal)
                (st (jH xZ a.tt) fun na=>
                 st (jH xZ b.tt) fun nb=>
                   orB (F (U na b.tt) xK)
                   (orB (F (I na b.tt) xK)
                   (orB (F (U a.tt nb) xK)
                        (F (I a.tt nb) xK)))))) nt)))))
       (fun c t3 _=>jR (motive:=fun _=>B0)
         (st (U a.tt b.tt) fun ab=>
          st (I a.tt b.tt) fun aob=>
            orB (F a.tt xK)
            (orB (F b.tt xK)
            (orB (F c.tt xK)
            (orB (F (U ab c.tt) xK)
            (orB (F (I aob c.tt) xK)
            (orB (F (I ab c.tt) xK)
            (orB (F (U aob c.tt) xK)
            (orB (F (I (U a.tt c.tt) b.tt) xK)
            (orB (F (U (I a.tt c.tt) b.tt) xK)
            (orB (F (I (U b.tt c.tt) a.tt) xK)
                 (F (U (I b.tt c.tt) a.tt) xK)))))))))))
         (fun _ _ _=>false) t3)
       t2)
     t)
   ws
def aC (ws:L0 W):ℕ:=
 jR (motive:=fun _=>ℕ) 0 (fun _ _ ih=>jc ih) ws
def vu (m60:ℕ) (vY vX:B0) (ym:ℕ->B0->ℕ->L0 W->B0)
   (ls:ℕ) (nt:B0) (pz:ℕ) (c:L0 W):B0:=
 Z (motive:=fun _=>B0)
   (Z (motive:=fun _=>B0) (ym ls nt pz c)
     (Z (motive:=fun _=>B0) false (ym ls nt pz c) (vI m60 c)) vX)
   (Z (motive:=fun _=>B0) false (ym ls nt pz c) (F (yj false c) m60))
   vY
def qY (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ws:L0 W)
   (a b:W) (sa sb yV:ℕ) (pre mid xY:L0 W) (yd:B0):B0:=
 st (Z (motive:=fun _=>ℕ) (U a.tt b.tt) (I a.tt b.tt) yd) fun tt=>
   Z (motive:=fun _=>B0) false
     (st (Z (motive:=fun _=>ℕ) (I a.a b.a) (U a.a b.a) yd) fun x=>
      st (Z (motive:=fun _=>ℕ) (U a.b b.b) (I a.b b.b) yd) fun y=>
      st (I x y) fun zc=>
      st (js (xG pz (U a.c b.c)) zc) fun pz0=>
        Z (motive:=fun _=>B0) false
          (Z (motive:=fun _=>B0) false
            (st (Z (motive:=fun _=>ℕ) (U a.lo b.lo) (I a.lo b.lo) yd) fun zlo=>
             st (Z (motive:=fun _=>ℕ) (U a.hi b.hi) (I a.hi b.hi) yd) fun zhi=>
             st (jH zlo zhi) fun zs1=>
             st (U zlo zs1) fun zs0=>
             st (I (I yV (yj d xY)) (Z (motive:=fun _=>ℕ) zs0 zs1 d)) fun baseZ=>
              ao mid xY fun m=>ao pre m fun r=>
                orB
                  (Z (motive:=fun _=>B0) false
                    (Z (motive:=fun _=>B0) false
                      (vu m60 false (Z (motive:=fun _=>B0) false (F sz xN) d) ym tt nt pz0 (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::r))
                      (F baseZ m60))
                    (jD (js sz 1) xN))
                (orB
                  (Z (motive:=fun _=>B0) false
                    (st (js pz0 a.c) fun pza=>
                      Z (motive:=fun _=>B0) false
                        (Z (motive:=fun _=>B0) false
                          (vu m60 (Z (motive:=fun _=>B0) false (F sz xN) d) (Z (motive:=fun _=>B0) false (F (jc sz) xN) d) ym tt nt pza (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::r))
                          (F (I baseZ sa) m60))
                        (F (U pza xQ) xQ))
                    (jD sz xN))
                (orB
                  (Z (motive:=fun _=>B0) false
                    (st (js pz0 b.c) fun pzb=>
                      Z (motive:=fun _=>B0) false
                        (Z (motive:=fun _=>B0) false
                          (vu m60 (Z (motive:=fun _=>B0) false (F sz xN) d) (Z (motive:=fun _=>B0) false (F (jc sz) xN) d) ym tt nt pzb (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::b::r))
                          (F (I baseZ sb) m60))
                        (F (U pzb xQ) xQ))
                    (jD sz xN))
                  (Z (motive:=fun _=>B0) false
                    (st (js (js pz0 a.c) b.c) fun pzab=>
                      Z (motive:=fun _=>B0) false
                        (vu m60 (Z (motive:=fun _=>B0) false (F (jc sz) xN) d) (Z (motive:=fun _=>B0) false (F (jc (jc sz)) xN) d) ym tt nt pzab (⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩::a::b::r))
                        (F (U pzab xQ) xQ))
                    (jD (jc sz) xN)))))
            (yQ xZ tt ws))
          (F (U pz0 xQ) xQ))
     (qv ls a.tt b.tt tt)
def qD (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ws:L0 W)
   (a:W) (sa:ℕ) (pre:L0 W) (rem mid:L0 W) (yV:ℕ):B0:=
 jR (motive:=fun _=>L0 W->ℕ->B0) (fun _ _=>false)
   (fun b xY ih mid yV=>
     st (yO d b) fun sb=>
       Z (motive:=fun _=>B0)
         (Z (motive:=fun _=>B0) (ih (b::mid) (I yV sb)) true
           (qY xZ m60 xQ d xN sz ls nt pz ym ws a b sa sb yV pre mid xY true))
         true
         (qY xZ m60 xQ d xN sz ls nt pz ym ws a b sa sb yV pre mid xY false))
   rem mid yV
def qg (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ws:L0 W)
   (rem pre:L0 W) (ya:ℕ):B0:=
 jR (motive:=fun _=>L0 W->ℕ->B0) (fun _ _=>false)
   (fun a xR ih pre ya=>
     st (yO d a) fun sa=>
       Z (motive:=fun _=>B0) (ih (a::pre) (I ya sa)) true
         (qD xZ m60 xQ d xN sz ls nt pz ym ws a sa pre xR [] ya))
   rem pre ya
def aG (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ws:L0 W)
   (a:W) (ya:ℕ) (pre xY:L0 W):B0:=
 st (jH xZ a.tt) fun tt=>
   Z (motive:=fun _=>B0) false
     (st (js pz a.c) fun pz0=>
       Z (motive:=fun _=>B0) false
         (Z (motive:=fun _=>B0) false
           (st (jH m60 a.lo) fun zlo=>
            st (jH m60 a.hi) fun zhi=>
            st (U a.hi a.s1) fun zs0=>
            st (I (I ya (yj true xY)) a.s1) fun baseZ=>
             ao pre xY fun r=>
               orB
                 (Z (motive:=fun _=>B0) false
                   (Z (motive:=fun _=>B0) false
                     (vu m60
                       (Z (motive:=fun _=>B0) true (F sz xN) xS)
                       (Z (motive:=fun _=>B0) false (F (jc sz) xN) xS)
                       ym tt xS pz0 (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::r))
                     (F baseZ m60))
                   (jD sz xN))
                 (Z (motive:=fun _=>B0) false
                   (st (js pz0 a.c) fun pza=>
                     Z (motive:=fun _=>B0) false
                       (vu m60
                         (Z (motive:=fun _=>B0) true (F (jc sz) xN) xS)
                         (Z (motive:=fun _=>B0) false (F (jc (jc sz)) xN) xS)
                         ym tt xS pza (⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩::a::r))
                       (F (U pza xQ) xQ))
                   (jD (jc sz) xN)))
           (yQ xZ tt ws))
         (F (U pz0 xQ) xQ))
     (zA ls a.tt tt)
def aL (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ws:L0 W)
   (rem pre:L0 W) (ya:ℕ):B0:=
 jR (motive:=fun _=>L0 W->ℕ->B0) (fun _ _=>false)
   (fun a xY ih pre ya=>
     Z (motive:=fun _=>B0) (ih (a::pre) (I ya a.s1)) true
       (aG xS xZ m60 xQ xN sz ls pz ym ws a ya pre xY))
   rem pre ya
def qL (xS:B0) (xZ xK m60 xQ:ℕ) (nk:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (ls:ℕ) (nt:B0) (pz:ℕ) (ws:L0 W):B0:=
 st (aC ws) fun sz=>
   st (jc nk) fun xN=>
     orB (ze xK ws)
       (Z (motive:=fun _=>B0)
         (Z (motive:=fun _=>B0) false (qg xZ m60 xQ false xN sz ls false pz ym ws ws [] 0)
           (F (yj false ws) m60))
         (Z (motive:=fun _=>B0)
           (orB (qg xZ m60 xQ true xN sz ls true pz ym ws ws [] 0)
                (aL xS xZ m60 xQ xN sz ls pz ym ws ws [] 0))
           (Z (motive:=fun _=>B0) false (qg xZ m60 xQ false xN sz ls true pz ym ws ws [] 0)
             (F (yj false ws) m60))
           (F sz (jc xN)))
         nt)
def noptF (xS:B0) (xZ xK ngoal m60 xQ:ℕ):ℕ->ℕ->B0->ℕ->L0 W->B0:=
 xI (motive:=fun _=>ℕ->B0->ℕ->L0 W->B0)
   (fun _ _ _ ws=>ze xK ws)
   (fun k ih=>
     xI (motive:=fun _=>ℕ->B0->ℕ->L0 W->B0)
       (fun _ nt _ ws=>vb nt xK ngoal ws)
       (fun k1 _=>
         xI (motive:=fun _=>ℕ->B0->ℕ->L0 W->B0)
           (fun _ nt _ ws=>vm nt xZ xK ngoal ws)
           (fun k2 _=>qL xS xZ xK m60 xQ (jc (jc k2)) ih)
           k1)
       k)
def sumC (ws:L0 W):ℕ:=
 jR (motive:=fun _=>ℕ) 0 (fun x _ ih=>xG x.c ih) ws
def okRoot (m60 xQ binit k:ℕ) (l:L0 W):B0:=
 !l.isEmpty&&jD l.length (k+1)&&
 F (U (js binit (sumC l)) xQ) xQ&&
 F (yj (!F l.length (k+1)) l) m60&&
 (if F l.length k then vI m60 l else true)
theorem all_first {β:Type} (L:L0 β) (f:β->B0) (c:ℕ)
   (h1:(L.take c).all f=true) (h2:(L.drop c).all f=true):L.all f=true:=by
 rw [← List.take_append_drop c L,List.all_append,h1,h2]; rfl
theorem all_next {β:Type} (L:L0 β) (f:β->B0) (s c:ℕ)
   (h1:((L.drop s).take c).all f=true) (h2:(L.drop (s+c)).all f=true):
   (L.drop s).all f=true:=by
 have h2':((L.drop s).drop c).all f=true:=by rwa [List.drop_drop]
 rw [← List.take_append_drop c (L.drop s),List.all_append,h1,h2']; rfl
theorem ball_nil {α:Type} {P:α->Prop}:∀ x∈([]:L0 α),P x:=fun _ h=>nomatch h
theorem ball_cons {α:Type} {P:α->Prop} {a:α} {l:L0 α} (ha:P a) (hl:∀ x∈l,P x):
   ∀ x∈a::l,P x:=fun _ h=>(je.mp h).elim (fun e=>e ▸ ha) (hl _)
def qr (pre mid xY:L0 W):L0 W:=pre.reverse++(mid.reverse++xY)
def vv (m60:ℕ) (vY vX:B0) (ls:ℕ) (nt:B0) (pz:ℕ) (c:L0 W):L0 St:=
 if vY then (if F (yj false c) m60 then [⟨ls,nt,pz,c⟩] else [])
 else if vX then (if vI m60 c then [⟨ls,nt,pz,c⟩] else [])
 else [⟨ls,nt,pz,c⟩]
def yT (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ) (ws:L0 W)
   (a b:W) (sa sb yV:ℕ) (r xY:L0 W) (yd:B0):L0 St:=
 let tt:=if yd then I a.tt b.tt else U a.tt b.tt
 if !qv ls a.tt b.tt tt then [] else
 let x:=if yd then U a.a b.a else I a.a b.a
 let y:=if yd then I a.b b.b else U a.b b.b
 let zc:=I x y
 let pz0:=js (xG pz (U a.c b.c)) zc
 if !F (U pz0 xQ) xQ then [] else
 if !yQ xZ tt ws then [] else
 let zlo:=if yd then I a.lo b.lo else U a.lo b.lo
 let zhi:=if yd then I a.hi b.hi else U a.hi b.hi
 let zs1:=jH zlo zhi
 let zs0:=U zlo zs1
 let nw:W:=⟨tt,zlo,zhi,zs0,zs1,x,y,zc⟩
 let baseZ:=I (I yV (yj d xY)) (if d then zs1 else zs0)
 (if jD (js sz 1) xN&&F baseZ m60
  then vv m60 false (d&&F sz xN) tt nt pz0 (nw::r) else [])++
 (let pza:=js pz0 a.c
  if jD sz xN&&F (U pza xQ) xQ&&F (I baseZ sa) m60
  then vv m60 (d&&F sz xN) (d&&F (jc sz) xN) tt nt pza (nw::a::r) else [])++
 (let pzb:=js pz0 b.c
  if jD sz xN&&F (U pzb xQ) xQ&&F (I baseZ sb) m60
  then vv m60 (d&&F sz xN) (d&&F (jc sz) xN) tt nt pzb (nw::b::r) else [])++
 (let pzab:=js (js pz0 a.c) b.c
  if jD (jc sz) xN&&F (U pzab xQ) xQ
  then vv m60 (d&&F (jc sz) xN) (d&&F (jc (jc sz)) xN) tt nt pzab (nw::a::b::r) else [])
def yZ (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ws:L0 W) (a:W) (sa:ℕ) (pre:L0 W):L0 W->L0 W->ℕ->L0 St
 | [],_,_=>[]
 | b::xY,mid,yV=>
   let sb:=yO d b
   let r:=qr pre mid xY
   yT xZ m60 xQ d xN sz ls nt pz ws a b sa sb yV r xY false++
   yT xZ m60 xQ d xN sz ls nt pz ws a b sa sb yV r xY true++
   yZ xZ m60 xQ d xN sz ls nt pz ws a sa pre xY (b::mid) (I yV sb)
def yC (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ws:L0 W):L0 W->L0 W->ℕ->L0 St
 | [],_,_=>[]
 | a::xR,pre,ya=>
   let sa:=yO d a
   yZ xZ m60 xQ d xN sz ls nt pz ws a sa pre xR [] ya++
   yC xZ m60 xQ d xN sz ls nt pz ws xR (a::pre) (I ya sa)
def vp (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ) (ws:L0 W)
   (a:W) (ya:ℕ) (r xY:L0 W):L0 St:=
 let tt:=jH xZ a.tt
 if !zA ls a.tt tt then [] else
 let pz0:=js pz a.c
 if !F (U pz0 xQ) xQ then [] else
 if !yQ xZ tt ws then [] else
 let zlo:=jH m60 a.lo
 let zhi:=jH m60 a.hi
 let zs0:=U a.hi a.s1
 let nw:W:=⟨tt,zlo,zhi,zs0,a.s1,a.b,a.a,a.c⟩
 let baseZ:=I (I ya (yj true xY)) a.s1
 (if jD sz xN&&F baseZ m60
  then vv m60 (!xS||F sz xN) (xS&&F (jc sz) xN) tt xS pz0 (nw::r) else [])++
 (let pza:=js pz0 a.c
  if jD (jc sz) xN&&F (U pza xQ) xQ
  then vv m60 (!xS||F (jc sz) xN) (xS&&F (jc (jc sz)) xN) tt xS pza (nw::a::r) else [])
def zH (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ) (ws:L0 W):
   L0 W->L0 W->ℕ->L0 St
 | [],_,_=>[]
 | a::xY,pre,ya=>
   vp xS xZ m60 xQ xN sz ls pz ws a ya (pre.reverse++xY) xY++
   zH xS xZ m60 xQ xN sz ls pz ws xY (a::pre) (I ya a.s1)
def kidsL (xS:B0) (xZ m60 xQ:ℕ) (nk:ℕ) (st0:St):L0 St:=
 let sz:=aC st0.ws
 let xN:=jc nk
 if !st0.nt then
   if F (yj false st0.ws) m60 then yC xZ m60 xQ false xN sz st0.ls false st0.pz st0.ws st0.ws [] 0 else []
 else if F sz (jc xN) then
   if F (yj false st0.ws) m60 then yC xZ m60 xQ false xN sz st0.ls true st0.pz st0.ws st0.ws [] 0 else []
 else
   yC xZ m60 xQ true xN sz st0.ls true st0.pz st0.ws st0.ws [] 0++
   zH xS xZ m60 xQ xN sz st0.ls st0.pz st0.ws st0.ws [] 0
def vj (tt:ℕ):L0 (ℕ × ℕ)->ℕ
 | []=>0
 | (m,_)::xR=>(if F (U tt m) 0 then 1 else 0)+64*vj tt xR
def vx (tt:ℕ):L0 (ℕ × ℕ)->ℕ
 | []=>0
 | (m,_)::xR=>(if F (U tt m) m then 1 else 0)+64*vx tt xR
def mkW (xJ:L0 (ℕ × ℕ)) (xL:L0 (ℕ × ℕ)) (w:ℕ):W:=
 let lo:=zS xJ w
 let hi:=zQ xJ w
 let s1:=jH lo hi
 let s0:=U lo s1
 let a:=vj w xL
 let b:=vx w xL
 ⟨w,lo,hi,s0,s1,a,b,I a b⟩
def qk:L0 ℕ->L0 ℕ->L0 ℕ
 | [],acc=>acc.reverse
 | x::xs,acc=>if acc.contains x then qk xs acc else qk xs (x::acc)
def mkInpw (NM:ℕ) (yz:L0 ℕ) (M xK:ℕ) (xL:L0 (ℕ × ℕ)):L0 W:=
 let xJ:=zf M xK (xH NM)
 let raw:=(yz.map (fun x=>U x M)).filter (fun y=>!F y 0&&!F y M)
 (qk raw []).map (mkW xJ xL)
def qO (M:ℕ) (xJ:L0 (ℕ × ℕ)) (xL:L0 (ℕ × ℕ)) (w:W):B0:=
 F (U w.tt M) w.tt&&!F w.tt 0&&!F w.tt M&&
 F w.lo (zS xJ w.tt)&&F w.hi (zQ xJ w.tt)&&
 F w.s1 (jH w.lo w.hi)&&F w.s0 (U w.lo w.s1)&&
 F w.a (vj w.tt xL)&&F w.b (vx w.tt xL)&&
 F w.c (I w.a w.b)
def checkNode (NM xP xM:ℕ) (yz:L0 ℕ)
   (M xK ngoal m60 xQ binit K:ℕ) (xL:L0 (ℕ × ℕ)) (inpw:L0 W):B0:=
 let xJ:=zf M xK (xH NM)
 F (U M xP) M&&
 F xK (U xM M)&&!F xK 0&&!F xK M&&
 F ngoal (jH M xK)&&
 F m60 (ai xJ.length)&&
 F xQ (xW xL.length)&&
 F binit (yK K xL)&&
 jD K 15&&
 xL.all (fun p=>F (U p.1 M) p.1&&
   !F (U xM p.1) 0&&!F (U xM p.1) p.1&&
   jD 1 p.2&&jD p.2 31)&&
 decide (inpw.map W.tt).Nodup&&
 inpw.all (qO M xJ xL)&&
 yz.all (fun x=>let y:=U x M; F y 0||F y M||(inpw.map W.tt).contains y)&&
 inpw.all (fun w=>(yz.map (fun x=>U x M)).contains w.tt)
def SubRefute (xM:ℕ) (avM:ℕ->F0 ℕ) (M k:ℕ):Prop:=
 ¬ yi (yl M) (yR M) (xM&&&M) k k (avM M)
def SubRefute1 (xM:ℕ) (avM:ℕ->F0 ℕ) (M k:ℕ):Prop:=
 ¬ yi (yl M) (yR M) (xM&&&M) k 1 (avM M)
theorem SubRefute.to_1not {xM:ℕ} {avM:ℕ->F0 ℕ} {M k:ℕ}
   (hk:1<=k) (h:SubRefute xM avM M k):SubRefute1 xM avM M k:=
 fun hb=>h (buildT_mono_t hb hk)
theorem permSubRefuteBy (xs:L0 (ℕ × ℕ)) {xM:ℕ} {avM:ℕ->F0 ℕ}
   {src dst k:ℕ}
   (maskOK:permGateWord xs dst=src)
   (goalOK:permGateWord xs (xM&&&dst)=xM&&&src)
   (inputsOK:(avM dst).image (permGateWord xs)=avM src)
   (lower:SubRefute xM avM src k):SubRefute xM avM dst k:=
 vK xs xM avM maskOK goalOK inputsOK lower
theorem permSubRefute1By (xs:L0 (ℕ × ℕ)) {xM:ℕ} {avM:ℕ->F0 ℕ}
   {src dst k:ℕ}
   (maskOK:permGateWord xs dst=src)
   (goalOK:permGateWord xs (xM&&&dst)=xM&&&src)
   (inputsOK:(avM dst).image (permGateWord xs)=avM src)
   (lower:SubRefute1 xM avM src k):SubRefute1 xM avM dst k:=
 vK xs xM avM maskOK goalOK inputsOK lower
theorem ax {α:Type} {f:α->B0} {L:L0 α}
   (he:L.isEmpty=true):L.all f=true:=by
 cases L with
 | nil=>rfl
 | cons _ _=>simp at he
theorem zG {α:Type} (f t:α) (b:B0):Z (motive:=fun _=>α) f t b=if b then t else f:=by
 cases b<;>rfl
lemma yG (a b:ℕ):U a b=a&&&b:=rfl
lemma ye (a b:ℕ):I a b=a|||b:=rfl
lemma zE (a b:ℕ):jH a b=a^^^b:=rfl
theorem zz (n:ℕ) (f:ℕ->B0):st n f=f n:=by cases n<;>rfl
theorem aK {α:Type} (n:ℕ) (f:ℕ->α):stT n f=f n:=by cases n<;>rfl
theorem vy (x y:B0):orB x y=(x||y):=by cases x<;>rfl
theorem am (ls a b s:ℕ) (h:ls=0∨ls=a∨ls=b∨ls < s):qv ls a b s=true:=by
 unfold qv; simp only [zG]
 rcases h with rfl | h | h | hlt
 · simp
 · subst h; simp [jv]
 · subst h; simp [jv]
 · have hble:jD s ls=false:=by
     cases hb:jD s ls
     · rfl
     · have:=xc.mp hb; omega
   split_ifs<;>simp_all
theorem az (ls a s:ℕ) (h:ls=0∨ls=a∨ls < s):zA ls a s=true:=by
 unfold zA; simp only [zG]
 rcases h with rfl | h | hlt
 · simp
 · subst h; simp [jv]
 · have hble:jD s ls=false:=by
     cases hb:jD s ls
     · rfl
     · have:=xc.mp hb; omega
   split_ifs<;>simp_all
theorem vn (d:B0):yj d []=0:=rfl
theorem yF (d:B0) (w:W) (ws:L0 W):yj d (w::ws)=(yO d w)|||yj d ws:=rfl
theorem zI (d:B0) (l1 l2:L0 W):yj d (l1++l2)=yj d l1|||yj d l2:=by
 induction l1 with
 | nil=>simp [vn]
 | cons x xs ih=>simp [yF,ih,xC]
theorem vG (d:B0) (ws:L0 W) (r:ℕ):
   (yj d ws).testBit r=ws.any (fun w=>(yO d w).testBit r):=by
 induction ws with
 | nil=>simp [vn]
 | cons w ws ih=>simp [yF,ih]
theorem aE (z:ℕ) (ws:L0 W):aJ z ws=decide (z∈ws.map W.tt):=by
 induction ws with
 | nil=>rfl
 | cons x xs ih=>
   change Z (motive:=fun _=>B0) (aJ z xs) true (F z x.tt)=_
   rw [zG,ih]
   by_cases h:z=x.tt
   · simp [h]
   · have hb:F z x.tt=false:=by
       cases hq:F z x.tt
       · rfl
       · exact absurd (jv.mp hq) h
     simp [h,hb]
lemma zo {xZ z:ℕ} {ws:L0 W} (h0:z≠0) (h1:z≠xZ) (hm:z∉ws.map W.tt):
   yQ xZ z ws=true:=by
 unfold yQ; simp only [zG,aE]
 have hb0:F z 0=false:=by cases h:F z 0; rfl; exact absurd (jv.mp h) h0
 have hb1:F z xZ=false:=by cases h:F z xZ; rfl; exact absurd (jv.mp h) h1
 simp [hb0,hb1,hm]
theorem qV (xs acc:L0 W) (k:L0 W->B0):ao xs acc k=k (xs.reverse++acc):=by
 induction xs generalizing acc with
 | nil=>rfl
 | cons x xs ih=>change ao xs (x::acc) k=_; rw [ih]; simp [xq]
theorem qm (xK:ℕ) (ws:L0 W):ze xK ws=decide (ws.map W.tt=[xK]):=by
 cases ws with
 | nil=>rfl
 | cons a t=>
   cases t with
   | nil=>
     change F a.tt xK=decide ([a.tt]=[xK])
     by_cases h:a.tt=xK
     · simp [h]
     · have hb:F a.tt xK=false:=by
         cases hq:F a.tt xK
         · rfl
         · exact absurd (jv.mp hq) h
       simp [h,hb]
   | cons b t2=>
     change false=decide (a.tt::b.tt::t2.map W.tt=[xK])
     simp
theorem qU (ws:L0 W):aC ws=ws.length:=by
 induction ws with
 | nil=>rfl
 | cons _ _ ih=>exact congrArg jc ih
theorem qi (m60:ℕ) (vY vX:B0) (ym:ℕ->B0->ℕ->L0 W->B0)
   (ls:ℕ) (nt:B0) (pz:ℕ) (c:L0 W):
   vu m60 vY vX ym ls nt pz c=
     (vv m60 vY vX ls nt pz c).any (fun s=>ym s.ls s.nt s.pz s.ws):=by
 unfold vu vv; simp only [zG]
 cases vY
 · simp only [J,↓reduceIte]
   cases vX
   · simp
   · simp only [↓reduceIte]; cases vI m60 c<;>simp
 · simp only [↓reduceIte]; cases F (yj false c) m60<;>simp
lemma vZ {α:Type} (c:B0) (l:L0 α) (f:α->B0):
   (if c=true then l else []).any f=(c&&l.any f):=by
 cases c<;>simp
theorem qT (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0)
   (ws:L0 W) (a b:W) (sa sb yV:ℕ) (pre mid xY:L0 W) (yd:B0):
   qY xZ m60 xQ d xN sz ls nt pz ym ws a b sa sb yV pre mid xY yd=
     (yT xZ m60 xQ d xN sz ls nt pz ws a b sa sb yV (qr pre mid xY) xY yd).any
       (fun s=>ym s.ls s.nt s.pz s.ws):=by
 unfold qY yT qr
 simp only [zz,zG,qV,vy,qi]
 have hd:∀ (b1:B0) (c:B0),(if b1=true then c else false)=(b1&&c):=by
   intro b1 c; cases b1<;>simp
 cases yd<;>simp only [↓reduceIte,J]
 · cases qv ls a.tt b.tt (U a.tt b.tt)
   · simp
   · simp only [↓reduceIte,jt,J]
     cases F (U (js (xG pz (U a.c b.c)) (I (I a.a b.a) (U a.b b.b))) xQ) xQ
     · simp
     · simp only [↓reduceIte,jt,J]
       cases yQ xZ (U a.tt b.tt) ws
       · simp
       · simp only [↓reduceIte,jt,J,xv,Bool.or_assoc,
           vZ,hd,Bool.and_assoc]
 · cases qv ls a.tt b.tt (I a.tt b.tt)
   · simp
   · simp only [↓reduceIte,jt,J]
     cases F (U (js (xG pz (U a.c b.c)) (I (U a.a b.a) (I a.b b.b))) xQ) xQ
     · simp
     · simp only [↓reduceIte,jt,J]
       cases yQ xZ (I a.tt b.tt) ws
       · simp
       · simp only [↓reduceIte,jt,J,xv,Bool.or_assoc,
           vZ,hd,Bool.and_assoc]
theorem qX (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0)
   (ws:L0 W) (a:W) (sa:ℕ) (pre:L0 W):
   ∀ rem mid yV,
     qD xZ m60 xQ d xN sz ls nt pz ym ws a sa pre rem mid yV=
       (yZ xZ m60 xQ d xN sz ls nt pz ws a sa pre rem mid yV).any (fun s=>ym s.ls s.nt s.pz s.ws):=by
 intro rem; induction rem with
 | nil=>intro _ _; rfl
 | cons b xY ih=>
   intro mid yV
   change st (yO d b) (fun sb=>
     Z (motive:=fun _=>B0)
       (Z (motive:=fun _=>B0) (qD xZ m60 xQ d xN sz ls nt pz ym ws a sa pre xY (b::mid) (I yV sb)) true
         (qY xZ m60 xQ d xN sz ls nt pz ym ws a b sa sb yV pre mid xY true))
       true
       (qY xZ m60 xQ d xN sz ls nt pz ym ws a b sa sb yV pre mid xY false))=_
   rw [zz,zG,zG,ih,qT,qT]
   simp only [yZ,xv]
   cases (yT xZ m60 xQ d xN sz ls nt pz ws a b sa (yO d b) yV (qr pre mid xY) xY false).any (fun s=>ym s.ls s.nt s.pz s.ws)<;>
   cases (yT xZ m60 xQ d xN sz ls nt pz ws a b sa (yO d b) yV (qr pre mid xY) xY true).any (fun s=>ym s.ls s.nt s.pz s.ws)<;>simp
theorem qZ (xZ m60 xQ:ℕ) (d:B0) (xN sz ls:ℕ) (nt:B0) (pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0)
   (ws:L0 W):
   ∀ rem pre ya,
     qg xZ m60 xQ d xN sz ls nt pz ym ws rem pre ya=
       (yC xZ m60 xQ d xN sz ls nt pz ws rem pre ya).any (fun s=>ym s.ls s.nt s.pz s.ws):=by
 intro rem; induction rem with
 | nil=>intro _ _; rfl
 | cons a xR ih=>
   intro pre ya
   change st (yO d a) (fun sa=>
     Z (motive:=fun _=>B0)
       (qg xZ m60 xQ d xN sz ls nt pz ym ws xR (a::pre) (I ya sa)) true
       (qD xZ m60 xQ d xN sz ls nt pz ym ws a sa pre xR [] ya))=_
   rw [zz,zG,ih,qX]
   simp only [yC,xv]
   cases (yZ xZ m60 xQ d xN sz ls nt pz ws a (yO d a) pre xR [] ya).any (fun s=>ym s.ls s.nt s.pz s.ws)<;>simp
theorem aH (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0)
   (ws:L0 W) (a:W) (ya:ℕ) (pre xY:L0 W):
   aG xS xZ m60 xQ xN sz ls pz ym ws a ya pre xY=
     (vp xS xZ m60 xQ xN sz ls pz ws a ya (pre.reverse++xY) xY).any
       (fun s=>ym s.ls s.nt s.pz s.ws):=by
 unfold aG vp
 simp only [zz,zG,qV,vy,qi]
 have hd:∀ (b1:B0) (c:B0),(if b1=true then c else false)=(b1&&c):=by
   intro b1 c; cases b1<;>simp
 have ho:∀ (b1:B0) (c:B0),(if b1=true then c else true)=(!b1||c):=by
   intro b1 c; cases b1<;>simp
 cases zA ls a.tt (jH xZ a.tt)
 · simp
 · simp only [↓reduceIte,jt,J]
   cases F (U (js pz a.c) xQ) xQ
   · simp
   · simp only [↓reduceIte,jt,J]
     cases yQ xZ (jH xZ a.tt) ws
     · simp
     · simp only [↓reduceIte,jt,J,xv,vZ,hd,ho,Bool.and_assoc]
theorem aF (xS:B0) (xZ m60 xQ:ℕ) (xN sz ls pz:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0)
   (ws:L0 W):
   ∀ rem pre ya,
     aL xS xZ m60 xQ xN sz ls pz ym ws rem pre ya=
       (zH xS xZ m60 xQ xN sz ls pz ws rem pre ya).any (fun s=>ym s.ls s.nt s.pz s.ws):=by
 intro rem; induction rem with
 | nil=>intro _ _; rfl
 | cons a xY ih=>
   intro pre ya
   change Z (motive:=fun _=>B0)
     (aL xS xZ m60 xQ xN sz ls pz ym ws xY (a::pre) (I ya a.s1)) true
     (aG xS xZ m60 xQ xN sz ls pz ym ws a ya pre xY)=_
   rw [zG,ih,aH]
   simp only [zH,xv]
   cases (vp xS xZ m60 xQ xN sz ls pz ws a ya (pre.reverse++xY) xY).any (fun s=>ym s.ls s.nt s.pz s.ws)<;>simp
theorem qM (xS:B0) (xZ xK m60 xQ:ℕ) (nk:ℕ)
   (ym:ℕ->B0->ℕ->L0 W->B0) (st0:St):
   qL xS xZ xK m60 xQ nk ym st0.ls st0.nt st0.pz st0.ws=
     (ze xK st0.ws||(kidsL xS xZ m60 xQ nk st0).any (fun s=>ym s.ls s.nt s.pz s.ws)):=by
 unfold qL kidsL
 simp only [zz,vy,zG,qZ,aF]
 congr 1
 cases st0.nt
 · simp only [J,xi,↓reduceIte]
   cases F (yj false st0.ws) m60<;>simp
 · simp only [jt,J,↓reduceIte]
   cases F (aC st0.ws) (jc (jc nk))
   · simp [xv]
   · cases F (yj false st0.ws) m60<;>simp
theorem expand_refute (xS:B0) (xZ xK ngoal m60 xQ k:ℕ) (L:L0 St)
   (h1:L.all (fun s=>!ze xK s.ws)=true)
   (h2:(L.flatMap (kidsL xS xZ m60 xQ (k+2))).all
     (fun s=>!noptF xS xZ xK ngoal m60 xQ (k+2) s.ls s.nt s.pz s.ws)=true):
   L.all (fun s=>!noptF xS xZ xK ngoal m60 xQ (k+3) s.ls s.nt s.pz s.ws)=true:=by
 rw [xm]; intro s hs
 change !qL xS xZ xK m60 xQ (k+2) (noptF xS xZ xK ngoal m60 xQ (k+2)) s.ls s.nt s.pz s.ws=true
 rw [qM]
 have hng:ze xK s.ws=false:=by simpa using xm.mp h1 s hs
 rw [hng,Bool.false_or,xh]
 cases h:(kidsL xS xZ m60 xQ (k+2) s).any (fun c=>noptF xS xZ xK ngoal m60 xQ (k+2) c.ls c.nt c.pz c.ws)
 · rfl
 · exfalso
   obtain ⟨c,hc,hnc⟩:=jQ.mp h
   have hm:c∈L.flatMap (kidsL xS xZ m60 xQ (k+2)):=List.mem_flatMap.mpr ⟨s,hs,hc⟩
   have:=xm.mp h2 c hm
   simp [hnc] at this
end UnifiedFastEval
section Soundness
def zF (x L:ℕ) (P:ℕ->Prop):Prop:=
 x < 64^L∧∀ l < L,xO x l<=1∧(xO x l=1->P l)
structure WWF (M:ℕ) (xJ:L0 (ℕ × ℕ)) (xL:L0 (ℕ × ℕ)) (w:W):Prop where
 sub:w.tt&&&M=w.tt
 hlo:w.lo=zS xJ w.tt
 hhi:w.hi=zQ xJ w.tt
 hs1:w.s1=w.lo^^^w.hi
 hs0:w.s0=w.lo&&&w.s1
 ha:zF w.a xL.length (fun l=>w.tt&&&(xL.getD l (0,0)).1=0)
 hb:zF w.b xL.length (fun l=>w.tt&&&(xL.getD l (0,0)).1=(xL.getD l (0,0)).1)
 hc:w.c=w.a|||w.b
lemma yr {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {w:W}
   (hw:WWF M xJ xL w):
   zF w.c xL.length (fun l=>xU (xL.getD l (0,0)).1 w.tt=true):=by
 refine ⟨hw.hc ▸ yN hw.ha.1 hw.hb.1,fun l hl=>?_⟩
 rw [hw.hc,vi]
 have ⟨ha1,haP⟩:=hw.ha.2 l hl
 have ⟨hb1,hbP⟩:=hw.hb.2 l hl
 obtain ⟨h1,h2⟩:=qh ha1 hb1
 refine ⟨h1,fun he=>(yf _ _).mpr ?_⟩
 rcases h2 he with ha | hb
 · exact V (haP ha)
 · exact G (hbP hb)
lemma yP {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {w:W}
   (hw:WWF M xJ xL w) (r:ℕ):
   w.s0.testBit r=if h:r < xJ.length then (w.tt.testBit xJ[r].1&&!w.tt.testBit xJ[r].2) else false:=by
 rw [hw.hs0,hw.hs1,hw.hlo,hw.hhi,jy,jf,yh,yg]
 split_ifs with hr
 · cases w.tt.testBit xJ[r].1<;>cases w.tt.testBit xJ[r].2<;>rfl
 · rfl
lemma vz {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {w:W}
   (hw:WWF M xJ xL w) (r:ℕ):
   (w.hi&&&w.s1).testBit r=if h:r < xJ.length then (!w.tt.testBit xJ[r].1&&w.tt.testBit xJ[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,jy,jf,yh,yg]
 split_ifs with hr
 · cases w.tt.testBit xJ[r].1<;>cases w.tt.testBit xJ[r].2<;>rfl
 · rfl
lemma yY {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {w:W}
   (hw:WWF M xJ xL w) (r:ℕ):
   w.s1.testBit r=if h:r < xJ.length then (w.tt.testBit xJ[r].1 !=w.tt.testBit xJ[r].2) else false:=by
 rw [hw.hs1,hw.hlo,hw.hhi,jf,yh,yg]
 split_ifs with hr
 · cases w.tt.testBit xJ[r].1<;>cases w.tt.testBit xJ[r].2<;>rfl
 · rfl
lemma au {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {a b:W}
   (ha:WWF M xJ xL a) (hb:WWF M xJ xL b):
   let tt:=a.tt&&&b.tt
   let lo:=a.lo&&&b.lo
   let hi:=a.hi&&&b.hi
   let s1:=lo^^^hi
   let s0:=lo&&&s1
   let xa:=a.a|||b.a
   let xb:=a.b&&&b.b
   WWF M xJ xL ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 · rw [yq,ha.sub,hb.sub]
 · rw [ha.hlo,hb.hlo,ag]
 · rw [ha.hhi,hb.hhi,ae]
 · refine ⟨yN ha.ha.1 hb.ha.1,fun l hl=>?_⟩
   rw [vi]
   have ⟨u1,uP⟩:=ha.ha.2 l hl; have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=qh u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only; rw [yq]
   rcases h2 he with h | h
   · rw [uP h,Nat.zero_and]
   · rw [vP h,Nat.and_zero]
 · refine ⟨yD ha.hb.1,fun l hl=>?_⟩
   rw [yH]
   have ⟨u1,uP⟩:=ha.hb.2 l hl; have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=zN u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only; rw [yq,uP (h2 he).1,vP (h2 he).2,jB]
lemma aI {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {a b:W}
   (ha:WWF M xJ xL a) (hb:WWF M xJ xL b):
   let tt:=a.tt|||b.tt
   let lo:=a.lo|||b.lo
   let hi:=a.hi|||b.hi
   let s1:=lo^^^hi
   let s0:=lo&&&s1
   let xa:=a.a&&&b.a
   let xb:=a.b|||b.b
   WWF M xJ xL ⟨tt,lo,hi,s0,s1,xa,xb,xa|||xb⟩:=by
 refine ⟨?_,?_,?_,rfl,rfl,?_,?_,rfl⟩
 · rw [yk,ha.sub,hb.sub]
 · rw [ha.hlo,hb.hlo,aD]
 · rw [ha.hhi,hb.hhi,aA]
 · refine ⟨yD ha.ha.1,fun l hl=>?_⟩
   rw [yH]
   have ⟨u1,uP⟩:=ha.ha.2 l hl; have ⟨v1,vP⟩:=hb.ha.2 l hl
   obtain ⟨h1,h2⟩:=zN u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only; rw [yk,uP (h2 he).1,vP (h2 he).2]; rfl
 · refine ⟨yN ha.hb.1 hb.hb.1,fun l hl=>?_⟩
   rw [vi]
   have ⟨u1,uP⟩:=ha.hb.2 l hl; have ⟨v1,vP⟩:=hb.hb.2 l hl
   obtain ⟨h1,h2⟩:=qh u1 v1
   refine ⟨h1,fun he=>?_⟩
   dsimp only; rw [yk]
   rcases h2 he with h | h
   · rw [uP h,jn,yJ (by rw [jF,jB])]
   · rw [vP h,yJ (by rw [jF,jB])]
lemma aw {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {a:W}
   (hM_p:∀ pq∈xJ,M.testBit pq.1=true∧M.testBit pq.2=true)
   (hL_sub:∀ p∈xL,p.1&&&M=p.1)
   (ha:WWF M xJ xL a):
   let m60:=2^xJ.length - 1
   let lo:=m60^^^a.lo
   let hi:=m60^^^a.hi
   WWF M xJ xL ⟨M^^^a.tt,lo,hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩:=by
 refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
 · apply X; intro r
   have hsub:=congrArg (fun n=>n.testBit r) ha.sub
   simp only [jy,jf] at hsub ⊢
   revert hsub; cases M.testBit r<;>cases a.tt.testBit r<;>simp
 · rw [ha.hlo,ah (fun pq h=>(hM_p pq h).1)]
 · rw [ha.hhi,af (fun pq h=>(hM_p pq h).2)]
 · rw [ha.hs1]
   apply X; intro r
   simp only [jf]
   cases (2^xJ.length - 1).testBit r<;>cases a.lo.testBit r<;>cases a.hi.testBit r<;>rfl
 · rw [ha.hs1,ha.hlo,ha.hhi]
   apply X; intro r
   simp only [jy,jf,ji,yh,yg]
   by_cases hr:r < xJ.length
   · simp only [hr,↓reduceDIte,decide_true]
     cases a.tt.testBit xJ[r].1<;>cases a.tt.testBit xJ[r].2<;>rfl
   · simp [hr]
 · refine ⟨ha.hb.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.hb.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:xL.getD l (0,0)∈xL:=by
     rw [jh,jJ hl]; exact ju hl
   dsimp only; rw [vc (hL_sub _ hmem),hP he,xE]
 · refine ⟨ha.ha.1,fun l hl=>?_⟩
   obtain ⟨h1,hP⟩:=ha.ha.2 l hl
   refine ⟨h1,fun he=>?_⟩
   have hmem:xL.getD l (0,0)∈xL:=by
     rw [jh,jJ hl]; exact ju hl
   dsimp only; rw [vc (hL_sub _ hmem),hP he,Nat.xor_zero]
 · rw [ha.hc,jn]
lemma zr {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {a b:W}
   (ha:WWF M xJ xL a) (hb:WWF M xJ xL b) (yd:B0):
   ∀ l < xL.length,
     let za:=if yd then a.a&&&b.a else a.a|||b.a
     let zb:=if yd then a.b|||b.b else a.b&&&b.b
     let zc:=za|||zb
     xO (a.c&&&b.c) l<=xO zc l:=by
 intro l hl
 have h1:=(ha.ha.2 l hl).1; have h2:=(ha.hb.2 l hl).1
 have h3:=(hb.ha.2 l hl).1; have h4:=(hb.hb.2 l hl).1
 rw [ha.hc,hb.hc]
 cases yd<;>simp only [↓reduceIte,J,yH,vi]
 · exact zO h1 h2 h3 h4
 · exact qz h1 h2 h3 h4
lemma ad (M p q a b z:ℕ) (hz:z∈yl M a b)
   (hd:z.testBit p≠z.testBit q):
   a.testBit p≠a.testBit q∨b.testBit p≠b.testBit q:=by
 simp only [yl,Y,H,N] at hz
 rcases hz.1 with rfl | rfl<;>revert hd<;>
   simp only [jy,jz]<;>
   cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma ap (M p q:ℕ) (hp:M.testBit p=true) (hq:M.testBit q=true)
   (a z:ℕ) (hz:z∈yR M a) (hd:z.testBit p≠z.testBit q):
   a.testBit p≠a.testBit q:=by
 simp only [yR,Y,N] at hz
 rcases hz with ⟨rfl,_⟩
 revert hd; simp only [jf,hp,hq]
 cases a.testBit p<;>cases a.testBit q<;>simp
lemma vH (M p q a b z:ℕ) (hz:z∈yl M a b)
   (hd:z.testBit p=true∧z.testBit q=false):
   (a.testBit p=true∧a.testBit q=false)∨(b.testBit p=true∧b.testBit q=false):=by
 simp only [yl,Y,H,N] at hz
 rcases hz.1 with rfl | rfl<;>revert hd<;>
   simp only [jy,jz]<;>
   cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma aj (M p q a b z:ℕ) (hz:z∈yl M a b)
   (hd:z.testBit p=false∧z.testBit q=true):
   (a.testBit p=false∧a.testBit q=true)∨(b.testBit p=false∧b.testBit q=true):=by
 simp only [yl,Y,H,N] at hz
 rcases hz.1 with rfl | rfl<;>revert hd<;>
   simp only [jy,jz]<;>
   cases a.testBit p<;>cases a.testBit q<;>cases b.testBit p<;>cases b.testBit q<;>simp
lemma yU {M xK:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false)
   {zs:L0 (B0 × ℕ)} {t:ℕ} {ws:L0 W} (hwf:∀ w∈ws,WWF M xJ xL w)
   (h:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset):
   yj true ws=2^xJ.length - 1:=by
 apply X; intro r
 rw [vG,ji]
 by_cases hr:r < xJ.length
 · simp only [hr,decide_true,jQ]
   have hpr:=hp _ (ju hr)
   have hgd:xK.testBit xJ[r].1≠xK.testBit xJ[r].2:=by simp [hpr.2.1,hpr.2.2.2]
   obtain ⟨w0,hw0,hd⟩:=zx (fun w=>w.testBit xJ[r].1≠w.testBit xJ[r].2)
     hgd (ad M xJ[r].1 xJ[r].2) (ap M xJ[r].1 xJ[r].2 hpr.1 hpr.2.2.1) h
   obtain ⟨w,hw,rfl⟩:=jA.mp (jq.mp hw0)
   refine ⟨w,hw,?_⟩
   change w.s1.testBit r=true
   rw [yY (hwf w hw)]; simp [hr,hd]
 · simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(yO true w).testBit r)
   · rfl
   · exfalso; obtain ⟨w,hw,hwr⟩:=jQ.mp h1
     change w.s1.testBit r=true at hwr
     rw [yY (hwf w hw)] at hwr; simp [hr] at hwr
lemma yn {M xK:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false)
   {k t:ℕ} {zs:L0 (B0 × ℕ)} {ws:L0 W} (hnd:(ws.map W.tt).Nodup)
   (hwf:∀ w∈ws,WWF M xJ xL w)
   (h:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset)
   (hle:zs.length<=k) (hcond:t=0∨ws.length=k+1):
   yj false ws=2^xJ.length - 1:=by
 apply X; intro r
 rw [vG,ji]
 by_cases hr:r < xJ.length
 · simp only [hr,decide_true,jQ]
   have hpr:=hp _ (ju hr)
   have hgd:xK.testBit xJ[r].1=true∧xK.testBit xJ[r].2=false:=⟨hpr.2.1,hpr.2.2.2⟩
   have hex:∃ w0∈(ws.map W.tt).toFinset,w0.testBit xJ[r].1=true∧w0.testBit xJ[r].2=false:=by
     rcases hcond with rfl | hc
     · exact zR (fun w=>w.testBit xJ[r].1=true∧w.testBit xJ[r].2=false)
         hgd (vH M xJ[r].1 xJ[r].2) h
     · have hcard_le:=yc h
       rw [jb hnd,jm,hc] at hcard_le
       have hzeq:zs.length=k:=by omega
       exact vf (fun w=>w.testBit xJ[r].1=true∧w.testBit xJ[r].2=false)
         hgd (vH M xJ[r].1 xJ[r].2) h (by rw [jb hnd,jm,hc,hzeq])
   obtain ⟨w0,hw0,hd⟩:=hex
   obtain ⟨w,hw,rfl⟩:=jA.mp (jq.mp hw0)
   refine ⟨w,hw,?_⟩
   change w.s0.testBit r=true
   rw [yP (hwf w hw)]; simp [hr,hd.1,hd.2]
 · simp only [hr,decide_false]
   cases h1:ws.any (fun w=>(yO false w).testBit r)
   · rfl
   · exfalso; obtain ⟨w,hw,hwr⟩:=jQ.mp h1
     change w.s0.testBit r=true at hwr
     rw [yP (hwf w hw)] at hwr; simp [hr] at hwr
theorem vJ {M xK:ℕ} {xJ:L0 (ℕ × ℕ)}
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false):
   ∀ (zs:L0 (B0 × ℕ)) (t:ℕ) (s:F0 ℕ),
     xT (yl M) (yR M) xK zs t s->s.card=zs.length->
     ∃ R S:F0 ℕ,R⊆s∧S⊆s∧Disjoint R S∧
       ∀ r (hr:r < xJ.length),
         (∃ w∈R,w.testBit xJ[r].1=true∧w.testBit xJ[r].2=false)∨
         (∃ w∈S,w.testBit xJ[r].1=false∧w.testBit xJ[r].2=true):=by
 intro zs; induction zs with
 | nil=>intro t s h hc; change s={xK} at h; simp [h] at hc
 | cons p zs ih=>
   rcases p with ⟨vh,z⟩
   intro t s htr hc
   cases vh with
   | false=>
     rcases htr with ⟨s',⟨A,xR,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have htcard:=yc htl; rw [O hzr] at htcard
     have hs':s=insert a (insert b xR):=by rw [hs]; ext x; simp
     by_cases hreuse:a∈xR∨b∈xR
     · have hrc:xR.card ≥ zs.length:=by
         rw [hs'] at hc; simp only [ja] at hc
         rcases hreuse with ha' | hb'
         · rw [Finset.insert_comm,jY ha'] at hc
           have:=jG b xR; omega
         · rw [jY hb'] at hc
           have:=jG a xR; omega
       have ht_eq:(insert z xR).card=zs.length+1:=by
         rw [O hzr]; omega
       refine ⟨s,∅,Finset.Subset.refl _,Finset.empty_subset _,Finset.disjoint_empty_right _,fun r hr=>?_⟩
       have hpr:=hp _ (ju hr)
       obtain ⟨w,hw,hd⟩:=vf (fun w=>w.testBit xJ[r].1=true∧w.testBit xJ[r].2=false)
         ⟨hpr.2.1,hpr.2.2.2⟩ (vH M xJ[r].1 xJ[r].2) htl ht_eq
       rcases H.mp hw with rfl | hw'
       · rcases vH M xJ[r].1 xJ[r].2 a b w hz hd with h1 | h2
         · exact V ⟨a,hs' ▸ by simp,h1⟩
         · exact V ⟨b,hs' ▸ by simp,h2⟩
       · exact V ⟨w,hs' ▸ by simp [hw'],hd⟩
     · push Not at hreuse; obtain ⟨ha_nr,hb_nr⟩:=hreuse
       have hsc:s.card=xR.card+2:=by
         rw [hs',O (by simp [hab,ha_nr]),O hb_nr]
       have ht_eq:(insert z xR).card=zs.length:=by
         rw [O hzr]; simp only [ja] at hc; omega
       obtain ⟨R',S',hR',hS',hdisj,hcov⟩:=ih t (insert z xR) htl ht_eq
       have hsubR:R'.erase z⊆xR:=fun u hu=>
         (H.mp (hR' (jo.mp hu).2)).resolve_left (jo.mp hu).1
       have hsubS:S'.erase z⊆xR:=fun u hu=>
         (H.mp (hS' (jo.mp hu).2)).resolve_left (jo.mp hu).1
       by_cases hzR:z∈R'
       · have hzS:z∉S':=Finset.disjoint_left.mp hdisj hzR
         have hSrest:S'⊆xR:=fun u hu=>(H.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
         refine ⟨insert a (insert b (R'.erase z)),S',
           hs' ▸ jg a (jg b hsubR),
           hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),?_,fun r hr=>?_⟩
         · rw [Finset.disjoint_left]; intro u hu huS
           rcases H.mp hu with rfl | hu1
           · exact ha_nr (hSrest huS)
           · rcases H.mp hu1 with rfl | hu2
             · exact hb_nr (hSrest huS)
             · exact Finset.disjoint_left.mp hdisj (jo.mp hu2).2 huS
         · rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
           · by_cases hwz:w=z
             · subst hwz
               rcases vH M xJ[r].1 xJ[r].2 a b w hz hw0 with h1 | h2
               · exact V ⟨a,by simp,h1⟩
               · exact V ⟨b,by simp,h2⟩
             · exact V ⟨w,by simp [hwz,hw],hw0⟩
           · exact G ⟨w,hw,hwA⟩
       · by_cases hzS:z∈S'
         · have hRrest:R'⊆xR:=fun u hu=>(H.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
           refine ⟨R',insert a (insert b (S'.erase z)),
             hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),
             hs' ▸ jg a (jg b hsubS),?_,fun r hr=>?_⟩
           · rw [Finset.disjoint_right]; intro u hu huR
             rcases H.mp hu with rfl | hu1
             · exact ha_nr (hRrest huR)
             · rcases H.mp hu1 with rfl | hu2
               · exact hb_nr (hRrest huR)
               · exact Finset.disjoint_right.mp hdisj (jo.mp hu2).2 huR
           · rcases hcov r hr with ⟨w,hw,hw0⟩ | ⟨w,hw,hwA⟩
             · exact V ⟨w,hw,hw0⟩
             · by_cases hwz:w=z
               · subst hwz
                 rcases aj M xJ[r].1 xJ[r].2 a b w hz hwA with h1 | h2
                 · exact G ⟨a,by simp,h1⟩
                 · exact G ⟨b,by simp,h2⟩
               · exact G ⟨w,by simp [hwz,hw],hwA⟩
         · have hRrest:R'⊆xR:=fun u hu=>(H.mp (hR' hu)).resolve_left (fun he=>hzR (he ▸ hu))
           have hSrest:S'⊆xR:=fun u hu=>(H.mp (hS' hu)).resolve_left (fun he=>hzS (he ▸ hu))
           exact ⟨R',S',hRrest.trans (fun u hu=>hs' ▸ by simp [hu]),hSrest.trans (fun u hu=>hs' ▸ by simp [hu]),hdisj,hcov⟩
   | true=>
     rcases htr with ⟨_,s',⟨A,xR,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have htcard:=yc htl; rw [O hzr] at htcard
     have hs':s=insert a xR:=by rw [hs]; ext x; simp
     have ha_nr:a∉xR:=by
       intro hm; rw [hs',jY hm] at hc; simp only [ja] at hc; omega
     have hsc:s.card=xR.card+1:=by rw [hs',O ha_nr]
     have ht_eq:(insert z xR).card=zs.length+1:=by
       rw [O hzr]; simp only [ja] at hc; omega
     have hzeq:z=M^^^a:=N.mp (Y.mp hz).1
     refine ⟨xR,{a},fun u hu=>hs' ▸ by simp [hu],xy.mpr (hs' ▸ by simp),
       Finset.disjoint_singleton_right.mpr ha_nr,fun r hr=>?_⟩
     have hpr:=hp _ (ju hr)
     obtain ⟨w,hw,hd⟩:=vf (fun w=>w.testBit xJ[r].1=true∧w.testBit xJ[r].2=false)
       ⟨hpr.2.1,hpr.2.2.2⟩ (vH M xJ[r].1 xJ[r].2) htl ht_eq
     rcases H.mp hw with rfl | hw'
     · right; refine ⟨a,jO _,?_⟩
       rw [hzeq,jf,jf,hpr.1,hpr.2.2.1] at hd
       cases ha1:a.testBit xJ[r].1<;>cases ha2:a.testBit xJ[r].2<;>simp_all
     · exact V ⟨w,hw',hd⟩
lemma vR {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (xR:L0 W) (hwf:∀ w∈xR,WWF M xJ xL w)
   (R S:F0 ℕ) (r0 sA:ℕ)
   (hR:R⊆(xR.map W.tt).toFinset) (hS:S⊆(xR.map W.tt).toFinset)
   (hcov:∀ r (hr:r < xJ.length),r0.testBit r=true∨sA.testBit r=true∨
     (∃ u∈R,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
     (∃ u∈S,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true))
   (hhi:∀ r,xJ.length<=r->r0.testBit r=false∧sA.testBit r=false):
   F (I (I r0 sA) (yj true xR)) (2^xJ.length - 1)=true:=by
 rw [jv,ye,ye]
 apply X; intro r
 rw [jz,jz,vG,ji]
 by_cases hr:r < xJ.length
 · simp only [hr,decide_true,jE]
   rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
   · exact V (V h1)
   · exact V (G h2)
   · right; rw [jQ]
     obtain ⟨w,hw,rfl⟩:=jA.mp (jq.mp (hR hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true; rw [yY (hwf w hw)]; simp [hr,hu1,hu2]
   · right; rw [jQ]
     obtain ⟨w,hw,rfl⟩:=jA.mp (jq.mp (hS hu))
     refine ⟨w,hw,?_⟩
     change w.s1.testBit r=true; rw [yY (hwf w hw)]; simp [hr,hu1,hu2]
 · simp only [hr,decide_false]
   have ⟨h1,h2⟩:=hhi r (xx hr)
   have h3:xR.any (fun w=>(yO true w).testBit r)=false:=by
     cases hq:xR.any (fun w=>(yO true w).testBit r)
     · rfl
     · exfalso; obtain ⟨w,hw,hwr⟩:=jQ.mp hq
       change w.s1.testBit r=true at hwr
       rw [yY (hwf w hw)] at hwr; simp [hr] at hwr
   simp [h1,h2,h3]
lemma zg {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}:
   ∀ (ws:L0 W),(ws.map W.tt).Nodup->(∀ w∈ws,WWF M xJ xL w)->
   ∀ (R S:F0 ℕ) (r0 sA:ℕ),
     R⊆(ws.map W.tt).toFinset->S⊆(ws.map W.tt).toFinset->Disjoint R S->
     (∀ r (hr:r < xJ.length),r0.testBit r=true∨sA.testBit r=true∨
       (∃ u∈R,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
       (∃ u∈S,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true))->
     (∀ r,xJ.length<=r->r0.testBit r=false∧sA.testBit r=false)->
     vd (2^xJ.length - 1) ws r0 sA=true:=by
 intro ws; induction ws with
 | nil=>
   intro _ _ R S r0 sA hR hS _ hcov hhi
   have hR0:R=∅:=Finset.subset_empty.mp (by simpa using hR)
   have hS0:S=∅:=Finset.subset_empty.mp (by simpa using hS)
   subst hR0 hS0
   change F (I r0 sA) (2^xJ.length - 1)=true
   rw [jv,ye]; apply X; intro r
   rw [jz,ji]
   by_cases hr:r < xJ.length
   · simp only [hr,decide_true,jE]
     rcases hcov r hr with h1 | h2 | ⟨_,hw,_⟩ | ⟨_,hw,_⟩
     · exact V h1
     · exact G h2
     · simp at hw
     · simp at hw
   · simp only [hr,decide_false]
     have ⟨h1,h2⟩:=hhi r (xx hr); simp [h1,h2]
 | cons w xR ih=>
   intro hnd hwf R S r0 sA hR hS hdisj hcov hhi
   have hnd':w.tt∉xR.map W.tt∧(xR.map W.tt).Nodup:=jd.mp hnd
   have hwf_w:=hwf w (by simp)
   have hwf_r:∀ x∈xR,WWF M xJ xL x:=fun x hx=>hwf x (jK _ hx)
   change (stT (U w.hi w.s1) (fun wA=>stT (yj true xR) (fun suf=>
     fun r0 sA=>Z (st (I r0 w.s0) (fun r1=>st (I sA wA) (fun s1=>
       Z (Z (orB
         (Z false (vd (2^xJ.length - 1) xR r1 sA) (F (I (I r1 sA) suf) (2^xJ.length - 1)))
         (Z false (vd (2^xJ.length - 1) xR r0 s1) (F (I (I r0 s1) suf) (2^xJ.length - 1))))
         (Z false (vd (2^xJ.length - 1) xR r1 sA) (F (I (I r1 sA) suf) (2^xJ.length - 1)))
         (F s1 sA))
         (Z false (vd (2^xJ.length - 1) xR r0 s1) (F (I (I r0 s1) suf) (2^xJ.length - 1)))
         (F r1 r0))))
       true (F (I r0 sA) (2^xJ.length - 1))))) r0 sA=true
   simp only [aK,zz,zG]
   by_cases hdone:F (I r0 sA) (2^xJ.length - 1)=true
   · simp only [hdone,↓reduceIte]
   · simp only [hdone,J,↓reduceIte]
     have hsub_er:∀ (A:F0 ℕ),A⊆((w::xR).map W.tt).toFinset->A.erase w.tt⊆(xR.map W.tt).toFinset:=by
       intro A hA u hu
       have hu':=jo.mp hu
       have hm:=jq.mp (hA hu'.2)
       exact jq.mpr ((je.mp hm).resolve_left hu'.1)
     have hhi_r1:∀ r,xJ.length<=r->(I r0 w.s0).testBit r=false∧sA.testBit r=false:=by
       intro r hr; have ⟨h1,h2⟩:=hhi r hr
       have hlt:¬ r < xJ.length:=by omega
       rw [ye,jz,yP hwf_w]; simp [h1,h2,hlt]
     have hhi_s1:∀ r,xJ.length<=r->r0.testBit r=false∧(I sA (U w.hi w.s1)).testBit r=false:=by
       intro r hr; have ⟨h1,h2⟩:=hhi r hr
       have hlt:¬ r < xJ.length:=by omega
       rw [ye,jz,yG,vz hwf_w]; simp [h1,h2,hlt]
     have hcov_R:w.tt∉S->∀ r (hr:r < xJ.length),(I r0 w.s0).testBit r=true∨sA.testBit r=true∨
         (∃ u∈R.erase w.tt,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
         (∃ u∈S,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true):=by
       intro hwS r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       · left; rw [ye,jz,h1]; rfl
       · right; left; exact h2
       · by_cases huw:u=w.tt
         · subst huw; left; rw [ye,jz,yP hwf_w]; simp [hr,hu1,hu2]
         · right; right; left; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
       · right; right; right; exact ⟨u,hu,hu1,hu2⟩
     have hcov_S:w.tt∉R->∀ r (hr:r < xJ.length),r0.testBit r=true∨(I sA (U w.hi w.s1)).testBit r=true∨
         (∃ u∈R,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
         (∃ u∈S.erase w.tt,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true):=by
       intro hwR r hr
       rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
       · left; exact h1
       · right; left; rw [ye,jz,h2]; rfl
       · right; right; left; exact ⟨u,hu,hu1,hu2⟩
       · by_cases huw:u=w.tt
         · subst huw; right; left; rw [ye,jz,yG,vz hwf_w]; simp [hr,hu1,hu2]
         · right; right; right; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
     by_cases hr1:F (I r0 w.s0) r0=true
     · simp only [hr1,↓reduceIte]
       have heq_r:I r0 w.s0=r0:=jv.mp hr1
       have hcov':∀ r (hr:r < xJ.length),r0.testBit r=true∨(I sA (U w.hi w.s1)).testBit r=true∨
           (∃ u∈R.erase w.tt,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
           (∃ u∈S.erase w.tt,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true):=by
         intro r hr
         rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
         · left; exact h1
         · right; left; rw [ye,jz,h2]; rfl
         · by_cases huw:u=w.tt
           · subst huw; left; rw [← heq_r,ye,jz,yP hwf_w]; simp [hr,hu1,hu2]
           · right; right; left; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
         · by_cases huw:u=w.tt
           · subst huw; right; left; rw [ye,jz,yG,vz hwf_w]; simp [hr,hu1,hu2]
           · right; right; right; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
       have hsuf:=vR xR hwf_r (R.erase w.tt) (S.erase w.tt) r0 (I sA (U w.hi w.s1))
         (hsub_er R hR) (hsub_er S hS) hcov' hhi_s1
       simp only [hsuf,↓reduceIte]
       exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) r0 (I sA (U w.hi w.s1))
         (hsub_er R hR) (hsub_er S hS) (hdisj.mono (jZ _ _) (jZ _ _)) hcov' hhi_s1
     · simp only [hr1,J,↓reduceIte]
       by_cases hs1:F (I sA (U w.hi w.s1)) sA=true
       · simp only [hs1,↓reduceIte]
         have heq_s:I sA (U w.hi w.s1)=sA:=jv.mp hs1
         have hcov':∀ r (hr:r < xJ.length),(I r0 w.s0).testBit r=true∨sA.testBit r=true∨
             (∃ u∈R.erase w.tt,u.testBit xJ[r].1=true∧u.testBit xJ[r].2=false)∨
             (∃ u∈S.erase w.tt,u.testBit xJ[r].1=false∧u.testBit xJ[r].2=true):=by
           intro r hr
           rcases hcov r hr with h1 | h2 | ⟨u,hu,hu1,hu2⟩ | ⟨u,hu,hu1,hu2⟩
           · left; rw [ye,jz,h1]; rfl
           · right; left; exact h2
           · by_cases huw:u=w.tt
             · subst huw; left; rw [ye,jz,yP hwf_w]; simp [hr,hu1,hu2]
             · right; right; left; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
           · by_cases huw:u=w.tt
             · subst huw; right; left; rw [← heq_s,ye,jz,yG,vz hwf_w]; simp [hr,hu1,hu2]
             · right; right; right; exact ⟨u,jo.mpr ⟨huw,hu⟩,hu1,hu2⟩
         have hsuf:=vR xR hwf_r (R.erase w.tt) (S.erase w.tt) (I r0 w.s0) sA
           (hsub_er R hR) (hsub_er S hS) hcov' hhi_r1
         simp only [hsuf,↓reduceIte]
         exact ih hnd'.2 hwf_r (R.erase w.tt) (S.erase w.tt) (I r0 w.s0) sA
           (hsub_er R hR) (hsub_er S hS) (hdisj.mono (jZ _ _) (jZ _ _)) hcov' hhi_r1
       · simp only [hs1,J,↓reduceIte,vy,jE]
         by_cases hwS:w.tt∈S
         · right
           have hwR:w.tt∉R:=Finset.disjoint_right.mp hdisj hwS
           have hRrest:R⊆(xR.map W.tt).toFinset:=fun u hu=>
             jq.mpr ((je.mp (jq.mp (hR hu))).resolve_left (fun he=>hwR (he ▸ hu)))
           have hsuf:=vR xR hwf_r R (S.erase w.tt) r0 (I sA (U w.hi w.s1)) hRrest (hsub_er S hS) (hcov_S hwR) hhi_s1
           simp only [hsuf,↓reduceIte]
           exact ih hnd'.2 hwf_r R (S.erase w.tt) r0 (I sA (U w.hi w.s1))
             hRrest (hsub_er S hS) (hdisj.mono_right (jZ _ _)) (hcov_S hwR) hhi_s1
         · left
           have hSrest:S⊆(xR.map W.tt).toFinset:=fun u hu=>
             jq.mpr ((je.mp (jq.mp (hS hu))).resolve_left (fun he=>hwS (he ▸ hu)))
           have hsuf:=vR xR hwf_r (R.erase w.tt) S (I r0 w.s0) sA (hsub_er R hR) hSrest (hcov_R hwS) hhi_r1
           simp only [hsuf,↓reduceIte]
           exact ih hnd'.2 hwf_r (R.erase w.tt) S (I r0 w.s0) sA
             (hsub_er R hR) hSrest (hdisj.mono_left (jZ _ _)) (hcov_R hwS) hhi_r1
lemma vq {M xK:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false)
   {k t:ℕ} {zs:L0 (B0 × ℕ)} {ws:L0 W} (hnd:(ws.map W.tt).Nodup)
   (hwf:∀ w∈ws,WWF M xJ xL w)
   (h:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset)
   (hle:zs.length<=k) (hc:ws.length=k):
   vI (2^xJ.length - 1) ws=true:=by
 unfold vI; rw [zG]
 by_cases h0:F (yj false ws) (2^xJ.length - 1)=true
 · simp only [h0,↓reduceIte]
 · simp only [h0,J,↓reduceIte]
   have hcard_le:=yc h
   rw [jb hnd,jm,hc] at hcard_le
   by_cases htight:zs.length+1=k
   · exfalso
     have hcut0:=yn hp hnd hwf h (Nat.le_refl _) (G (by omega))
     simp [hcut0] at h0
   · have hzeq:zs.length=k:=by omega
     obtain ⟨R,S,hR,hS,hdisj,hcov⟩:=
       vJ hp zs t (ws.map W.tt).toFinset h (by rw [jb hnd,jm,hc,hzeq])
     exact zg ws hnd hwf R S 0 0 hR hS hdisj
       (fun r hr=>G (G (hcov r hr))) (fun _ _=>⟨by simp,by simp⟩)
lemma yS {ws:L0 W} {x:ℕ} (hnd:(ws.map W.tt).Nodup)
   (h:(ws.map W.tt).toFinset={x}):∃ a,ws=[a]∧a.tt=x:=by
 have hlen:ws.length=1:=by rw [← jm W.tt,← jb hnd,h,jk]
 match ws,hlen,h with
 | [a],_,h=>
   have ha:a.tt∈({x}:F0 ℕ):=h ▸ by simp
   exact ⟨a,rfl,N.mp ha⟩
lemma zZ {α:Type} {ws:L0 α} {a b:α} (ha:a∈ws) (hb:b∈ws) (hab:a≠b):
   ∃ l0 l1 xY,
     ws=l0++(a::(l1++(b::xY)))∨ws=l0++(b::(l1++(a::xY))):=by
 induction ws with
 | nil=>simp at ha
 | cons x xs ih=>
   rcases je.mp ha with rfl | ha'
   · have hb':b∈xs:=(je.mp hb).resolve_left (Ne.symm hab)
     obtain ⟨l1,xY,hxs⟩:=List.append_of_mem hb'
     exact ⟨[],l1,xY,V (by simp [hxs])⟩
   · rcases je.mp hb with rfl | hb'
     · obtain ⟨l1,xY,hxs⟩:=List.append_of_mem ha'
       exact ⟨[],l1,xY,G (by simp [hxs])⟩
     · obtain ⟨l0,l1,xY,h | h⟩:=ih ha' hb'
       · exact ⟨x::l0,l1,xY,V (by simp [h])⟩
       · exact ⟨x::l0,l1,xY,G (by simp [h])⟩
lemma vL {M xK:ℕ} {nt:B0} {t:ℕ} {zs:L0 (B0 × ℕ)} {ws:L0 W}
   (hnd:(ws.map W.tt).Nodup) (hnt:nt=false->t=0)
   (h:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset) (hle:zs.length<=1):
   vb nt xK (M^^^xK) ws=true:=by
 cases zs with
 | nil=>
   obtain ⟨a,rfl,ha⟩:=yS hnd h
   simp [vb,vy,ha]
 | cons p zs=>
   rcases p with ⟨vh,z⟩
   have hz0:zs=[]:=jX (by simp only [ja] at hle; omega)
   subst hz0
   cases vh with
   | false=>
     rcases h with ⟨s',⟨A,xR,⟨a,b,hab,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     change insert z xR={xK} at htl
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have hr0:xR=∅:=by
       have hc:=congrArg Finset.card htl
       rw [O hzr,jk] at hc
       exact Finset.card_eq_zero.mp (by omega)
     subst hr0
     have hzg:z=xK:=Finset.singleton_injective (by simpa using htl)
     subst hzg
     have hs':(ws.map W.tt).toFinset={a,b}:=by simpa using hs
     have hlen:ws.length=2:=by
       rw [← jm W.tt,← jb hnd,hs',Finset.card_pair hab]
     match ws,hlen,hs' with
     | [x,y],_,hs'=>
       have hxy_fs:({x.tt,y.tt}:F0 ℕ)={a,b}:=by simpa using hs'
       have hxy:(x.tt=a∧y.tt=b)∨(x.tt=b∧y.tt=a):=by
         have hx:x.tt∈({a,b}:F0 ℕ):=hxy_fs ▸ by simp
         have hy:y.tt∈({a,b}:F0 ℕ):=hxy_fs ▸ by simp
         simp only [H,N] at hx hy
         have hne:x.tt≠y.tt:=by simpa using (jd.mp hnd).1
         rcases hx with h1 | h1<;>rcases hy with h2 | h2<;>
           first | exact absurd (h1.trans h2.symm) hne | exact V ⟨h1,h2⟩ | exact G ⟨h1,h2⟩
       simp only [yl,Y,H,N] at hz
       rcases hxy with ⟨h1,h2⟩ | ⟨h1,h2⟩
       · rcases hz.1 with he | he<;>simp [vb,vy,h1,h2,← he]
       · rcases hz.1 with he | he
         · simp only [vb,vy,jE,jv,yG]; left; rw [h1,h2,jr,← he]
         · simp only [vb,vy,jE,jv,ye]; right; rw [h1,h2,jn,← he]
   | true=>
     rcases h with ⟨ht,s',⟨A,xR,⟨a,rfl,hz⟩,hout,hs,rfl⟩,htl⟩
     have hnt_t:nt=true:=by cases nt; exact absurd (hnt rfl) (by omega); rfl
     subst hnt_t
     change insert z xR={xK} at htl
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have hr0:xR=∅:=by
       have hc:=congrArg Finset.card htl
       rw [O hzr,jk] at hc
       exact Finset.card_eq_zero.mp (by omega)
     subst hr0
     have hzg:z=xK:=Finset.singleton_injective (by simpa using htl)
     subst hzg
     have hs':(ws.map W.tt).toFinset={a}:=by simpa using hs
     obtain ⟨x,rfl,hx⟩:=yS hnd hs'
     simp only [yR,Y,N] at hz
     have hae:a=M^^^z:=by
       have:=congrArg (M^^^·) hz.1; simpa [← xo] using this.symm
     simp [vb,vy,hx,hae]
lemma zW {M xK:ℕ} {nt:B0} {t:ℕ} {zs:L0 (B0 × ℕ)} {ws:L0 W}
   (hnd:(ws.map W.tt).Nodup) (hsub:∀ w∈ws,w.tt&&&M=w.tt) (ht0:xK≠0) (ht1:xK≠M)
   (hnt:nt=false->t=0)
   (h:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset) (hle:zs.length<=2):
   vm nt M xK (M^^^xK) ws=true:=by
 have hcomp_and_or:∀ a:ℕ,a&&&M=a->(M^^^a)&&&a=0∧(M^^^a)|||a=M:=by
   intro a ha; constructor
   · apply X; intro r
     have hr:=congrArg (fun n=>n.testBit r) ha
     simp only [jy,jf,Nat.zero_testBit] at hr ⊢
     revert hr; cases M.testBit r<;>cases a.testBit r<;>simp
   · apply X; intro r
     have hr:=congrArg (fun n=>n.testBit r) ha
     simp only [jy,jz,jf] at hr ⊢
     revert hr; cases M.testBit r<;>cases a.testBit r<;>simp
 by_cases h1:zs.length<=1
 · have hr1:=vL hnd hnt h h1
   cases ws with
   | nil=>simp [vb] at hr1
   | cons a t=>
     cases t with
     | nil=>simpa [vm,vb] using hr1
     | cons b t2=>
       cases t2 with
       | nil=>
         simp only [vb,vy,jE,jv] at hr1
         simp only [vm,zz,vy,jE,jv]
         rcases hr1 with h | h
         · right; right; left; exact h
         · right; right; right; left; exact h
       | cons _ _=>simp [vb] at hr1
 · have hlen2:zs.length=2:=by omega
   have hcard_ws:=yc h
   rw [jb hnd,jm,hlen2] at hcard_ws
   match zs,hlen2 with
   | [(u1,z1),(u2,z2)],_=>
     have hdecomp:(u1=true->1<=t)∧(u2=true->1<=t - u1.toNat)∧
         ∃ s1 s2,yB (yl M) (yR M) (ws.map W.tt).toFinset u1 z1 s1∧
           yB (yl M) (yR M) s1 u2 z2 s2∧s2={xK}:=by
       cases u1<;>cases u2
       · rcases h with ⟨s1,hs1,s2,hs2,htl⟩; exact ⟨(fun h=>by
       cases h),(fun h=>by cases h),s1,s2,hs1,hs2,htl⟩
       · rcases h with ⟨s1,hs1,ht2,s2,hs2,htl⟩; exact ⟨(fun h=>by
       cases h),(fun _=>ht2),s1,s2,hs1,hs2,htl⟩
       · rcases h with ⟨ht1,s1,hs1,s2,hs2,htl⟩; exact ⟨(fun _=>ht1),(fun h=>by
       cases h),s1,s2,hs1,hs2,htl⟩
       · rcases h with ⟨ht1,s1,hs1,ht2,s2,hs2,htl⟩; exact ⟨(fun _=>ht1),(fun _=>ht2),s1,s2,hs1,hs2,htl⟩
     obtain ⟨hu1_t,hu2_t,s1,s2,⟨A1,rest1,hok1,hout1,hs0,rfl⟩,⟨A2,rest2,hok2,hout2,hs1,rfl⟩,htl⟩:=hdecomp
     have hzr2:z2∉rest2:=fun hm=>hout2 (hs1 ▸ jj _ hm)
     have hr20:rest2=∅:=by
       have hc:=congrArg Finset.card htl
       rw [O hzr2,jk] at hc
       exact Finset.card_eq_zero.mp (by omega)
     subst hr20
     have hz2g:z2=xK:=Finset.singleton_injective (by simpa using htl)
     subst z2
     have hs1':insert z1 rest1=A2:=by simpa using hs1
     have hzr1:z1∉rest1:=fun hm=>hout1 (hs0 ▸ jj _ hm)
     have hws_ne:ws≠[]:=by
       intro he; subst he; simp only [List.map_nil,List.toFinset_nil] at hs0
       cases u1
       · rcases hok1 with ⟨a,_,_,rfl,_⟩
         exact absurd (hs0 ▸ jx _ (by simp):a∈(∅:F0 ℕ)) (Finset.notMem_empty a)
       · rcases hok1 with ⟨a,rfl,_⟩
         exact absurd (hs0 ▸ jx _ (by simp):a∈(∅:F0 ℕ)) (Finset.notMem_empty a)
     match ws,hcard_ws,hws_ne with
     | [x],_,_=>
       have hxfs:({x.tt}:F0 ℕ)=A1 ∪ rest1:=by simpa using hs0
       cases u1
       · exfalso
         rcases hok1 with ⟨a,b,hab,rfl,_⟩
         have ha:a∈({x.tt}:F0 ℕ):=hxfs ▸ jx _ (by simp)
         have hb:b∈({x.tt}:F0 ℕ):=hxfs ▸ jx _ (by simp)
         simp only [N] at ha hb; exact hab (ha.trans hb.symm)
       · rcases hok1 with ⟨a,rfl,hz1⟩
         have hxa:x.tt=a:=(N.mp (hxfs ▸ jx _ (by simp))).symm
         have hz1_eq:z1=M^^^a:=N.mp (Y.mp hz1).1
         have hr1_sub:rest1⊆{a}:=by
           intro u hu; have:u∈({x.tt}:F0 ℕ):=hxfs ▸ jj _ hu
           simpa [hxa] using this
         cases u2
         · exfalso
           rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
           have hsub2:({u,v}:F0 ℕ)⊆{z1,a}:=hs1' ▸ jg z1 hr1_sub
           have hu:u=z1∨u=a:=by simpa using hsub2 (by simp)
           have hv:v=z1∨v=a:=by simpa using hsub2 (by simp)
           have huv_pair:(u=z1∧v=a)∨(u=a∧v=z1):=by
             rcases hu with rfl | rfl<;>rcases hv with rfl | rfl<;>
               first | exact absurd rfl huv | exact V ⟨rfl,rfl⟩ | exact G ⟨rfl,rfl⟩
           have hza:=hcomp_and_or a (hxa ▸ hsub x (by simp))
           simp only [yl,Y,H,N] at hz2
           rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
           · rcases hz2.1 with h | h
             · exact ht0 (h.trans (hz1_eq ▸ hza.1))
             · exact ht1 (h.trans (hz1_eq ▸ hza.2))
           · rcases hz2.1 with h | h
             · exact ht0 (h.trans (jr _ _ ▸ hz1_eq ▸ hza.1))
             · exact ht1 (h.trans (jn _ _ ▸ hz1_eq ▸ hza.2))
         · rcases hok2 with ⟨u,rfl,hz2⟩
           have hu_eq:z1=u:=N.mp (hs1' ▸ jl z1 rest1)
           have hz2_eq:xK=M^^^z1:=by
             have:=N.mp (Y.mp hz2).1
             rwa [← hu_eq] at this
           have hxt:x.tt=xK:=by rw [hz2_eq,hz1_eq,← xo,xE,Nat.zero_xor,hxa]
           simp [vm,vy,hxt]
     | [x,y],_,_=>
       have hndxy:x.tt≠y.tt:=by simpa using (jd.mp hnd).1
       have hxyfs:({x.tt,y.tt}:F0 ℕ)=A1 ∪ rest1:=by simpa using hs0
       have hmem_xy:∀ u,u∈A1 ∪ rest1->u=x.tt∨u=y.tt:=fun u hu=>by
         rw [← hxyfs] at hu; simpa only [H,N] using hu
       cases u1
       · rcases hok1 with ⟨a,b,hab,rfl,hz1⟩
         have hab_xy:(a=x.tt∧b=y.tt)∨(a=y.tt∧b=x.tt):=by
           have ha:=hmem_xy a (jx _ (by simp))
           have hb:=hmem_xy b (jx _ (by simp))
           rcases ha with rfl | rfl<;>rcases hb with rfl | rfl<;>
             first | exact absurd rfl hab | exact V ⟨rfl,rfl⟩ | exact G ⟨rfl,rfl⟩
         have hz1_op:z1=x.tt&&&y.tt∨z1=x.tt|||y.tt:=by
           simp only [yl,Y,H,N] at hz1
           rcases hab_xy with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
           · exact hz1.1
           · rcases hz1.1 with h | h
             · left; rw [h,jr]
             · right; rw [h,jn]
         cases u2
         · rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
           simp only [vm,zz,vy,jE,jv,yG,ye]
           have hz1_uv:z1=u∨z1=v:=by
             have:z1∈({u,v}:F0 ℕ):=hs1' ▸ jl _ _
             simpa using this
           have hother:∃ w,(w=x.tt∨w=y.tt)∧((u=z1∧v=w)∨(u=w∧v=z1)):=by
             rcases hz1_uv with rfl | rfl
             · have hv:v∈rest1:=(H.mp (hs1'.symm ▸ (by simp:v∈({z1,v}:F0 ℕ)))).resolve_left huv.symm
               exact ⟨v,hmem_xy v (jj _ hv),V ⟨rfl,rfl⟩⟩
             · have hu:u∈rest1:=(H.mp (hs1'.symm ▸ (by simp:u∈({u,z1}:F0 ℕ)))).resolve_left huv
               exact ⟨u,hmem_xy u (jj _ hu),G ⟨rfl,rfl⟩⟩
           obtain ⟨w,hw,hpair⟩:=hother
           simp only [yl,Y,H,N] at hz2
           have htz:xK=z1&&&w∨xK=z1|||w:=by
             rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
             · exact hz2.1
             · rcases hz2.1 with h | h
               · left; rw [h,jr]
               · right; rw [h,jn]
           have habsorb:∀ p q:ℕ,(p&&&q)&&&p=p&&&q∧(p&&&q)|||p=p∧
               (p|||q)&&&p=p∧(p|||q)|||p=p|||q:=fun p q=>by
             refine ⟨?_,?_,?_,?_⟩<;>(apply X; intro r; simp only [jy,jz]; cases p.testBit r<;>cases q.testBit r<;>rfl)
           rcases hz1_op with rfl | rfl<;>rcases hw with rfl | rfl<;>rcases htz with h | h
           · right; right; left; rw [h,(habsorb x.tt y.tt).1]
           · left; rw [h,(habsorb x.tt y.tt).2.1]
           · right; right; left; rw [h,jr x.tt y.tt,(habsorb y.tt x.tt).1,jr]
           · right; left; rw [h,jr x.tt y.tt,(habsorb y.tt x.tt).2.1]
           · left; rw [h,(habsorb x.tt y.tt).2.2.1]
           · right; right; right; left; rw [h,(habsorb x.tt y.tt).2.2.2]
           · right; left; rw [h,jn x.tt y.tt,(habsorb y.tt x.tt).2.2.1]
           · right; right; right; left; rw [h,jn x.tt y.tt,(habsorb y.tt x.tt).2.2.2,jn]
         · rcases hok2 with ⟨u,rfl,hz2⟩
           have hnt_t:nt=true:=by
             cases nt
             · have:=hu2_t rfl; have:=hnt rfl; simp at*; omega
             · rfl
           subst hnt_t
           simp only [vm,zz,vy,jE,jv,yG,ye,zE]
           have hu_eq:z1=u:=N.mp (hs1' ▸ jl z1 rest1)
           have hz2_eq:z1=M^^^xK:=by
             have h1:=N.mp (Y.mp hz2).1
             rw [← hu_eq] at h1
             have:=congrArg (M^^^·) h1; simpa [← xo] using this.symm
           rcases hz1_op with he | he
           · right; right; right; right; left; exact he.symm.trans hz2_eq
           · right; right; right; right; right; left; exact he.symm.trans hz2_eq
       · rcases hok1 with ⟨a,rfl,hz1⟩
         have hnt_t:nt=true:=by
           cases nt
           · have:=hu1_t rfl; have:=hnt rfl; omega
           · rfl
         subst hnt_t
         simp only [vm,zz,vy,jE,jv,yG,ye,zE]
         have ha_xy:a=x.tt∨a=y.tt:=hmem_xy a (jx _ (by simp))
         have hz1_eq:z1=M^^^a:=N.mp (Y.mp hz1).1
         cases u2
         · rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
           have hz1_uv:z1=u∨z1=v:=by
             have:z1∈({u,v}:F0 ℕ):=hs1' ▸ jl _ _
             simpa using this
           have hother:∃ w,(w=x.tt∨w=y.tt)∧((u=z1∧v=w)∨(u=w∧v=z1)):=by
             rcases hz1_uv with rfl | rfl
             · have hv:v∈rest1:=(H.mp (hs1'.symm ▸ (by simp:v∈({z1,v}:F0 ℕ)))).resolve_left huv.symm
               exact ⟨v,hmem_xy v (jj _ hv),V ⟨rfl,rfl⟩⟩
             · have hu:u∈rest1:=(H.mp (hs1'.symm ▸ (by simp:u∈({u,z1}:F0 ℕ)))).resolve_left huv
               exact ⟨u,hmem_xy u (jj _ hu),G ⟨rfl,rfl⟩⟩
           obtain ⟨w,hw,hpair⟩:=hother
           simp only [yl,Y,H,N] at hz2
           have htz:xK=z1&&&w∨xK=z1|||w:=by
             rcases hpair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
             · exact hz2.1
             · rcases hz2.1 with h | h
               · left; rw [h,jr]
               · right; rw [h,jn]
           rcases ha_xy with rfl | rfl<;>rcases hw with rfl | rfl
           · exfalso
             have hza:=hcomp_and_or x.tt (hsub x (by simp))
             rcases htz with h | h
             · exact ht0 (h.trans (hz1_eq ▸ hza.1))
             · exact ht1 (h.trans (hz1_eq ▸ hza.2))
           · rcases htz with h | h
             · right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
             · right; right; right; right; right; right; right; left; exact (hz1_eq ▸ h).symm
           · rcases htz with h | h
             · right; right; right; right; right; right; right; right; left; rw [jr]; exact (hz1_eq ▸ h).symm
             · right; right; right; right; right; right; right; right; right; rw [jn]; exact (hz1_eq ▸ h).symm
           · exfalso
             have hza:=hcomp_and_or y.tt (hsub y (by simp))
             rcases htz with h | h
             · exact ht0 (h.trans (hz1_eq ▸ hza.1))
             · exact ht1 (h.trans (hz1_eq ▸ hza.2))
         · rcases hok2 with ⟨u,rfl,hz2⟩
           have hu_eq:z1=u:=N.mp (hs1' ▸ jl z1 rest1)
           have hz2_eq:xK=M^^^z1:=by
             have h1:=N.mp (Y.mp hz2).1
             rwa [← hu_eq] at h1
           have hat:a=xK:=by rw [hz2_eq,hz1_eq,← xo,xE,Nat.zero_xor]
           rcases ha_xy with rfl | rfl
           · left; exact hat
           · right; left; exact hat
     | [x,y,w],_,_=>
       have hnd3:x.tt≠y.tt∧x.tt≠w.tt∧y.tt≠w.tt:=by
         have h1:=jd.mp hnd
         have h2:=jd.mp h1.2
         exact ⟨fun he=>h1.1 (by simp [he]),fun he=>h1.1 (by simp [he]),fun he=>h2.1 (by simp [he])⟩
       have h3fs:({x.tt,y.tt,w.tt}:F0 ℕ)=A1 ∪ rest1:=by simpa using hs0
       have hcard3:(A1 ∪ rest1).card=3:=by
         rw [← h3fs,O (by simp [hnd3.1,hnd3.2.1]),
             O (by simp [hnd3.2.2]),jk]
       cases u1
       · rcases hok1 with ⟨a,b,hab,rfl,hz1⟩
         cases u2
         · rcases hok2 with ⟨u,v,huv,rfl,hz2⟩
           have hrcard:rest1.card=1:=by
             have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
             rw [O hzr1] at hc2; omega
           obtain ⟨c,hc_eq⟩:=Finset.card_eq_one.mp hrcard
           subst hc_eq
           have huv_pair:(u=z1∧v=c)∨(u=c∧v=z1):=by
             have h1:u∈({z1,c}:F0 ℕ):=hs1' ▸ by simp
             have h2:v∈({z1,c}:F0 ℕ):=hs1' ▸ by simp
             simp only [H,N] at h1 h2
             rcases h1 with rfl | rfl<;>rcases h2 with rfl | rfl<;>
               first | exact absurd rfl huv | exact V ⟨rfl,rfl⟩ | exact G ⟨rfl,rfl⟩
           have habc:({a,b,c}:F0 ℕ)={x.tt,y.tt,w.tt}:=by
             rw [h3fs]; ext q; simp only [xj,H,N,or_assoc]
           have ha_nc:a≠c:=by
             intro he; subst he
             have:({a,b}:F0 ℕ) ∪ {a}={a,b}:=by ext q; simp
             rw [this] at hcard3; have:=jG a {b}; simp at this; omega
           have hb_nc:b≠c:=by
             intro he; subst he
             have:({a,b}:F0 ℕ) ∪ {b}={a,b}:=by ext q; simp
             rw [this] at hcard3; have:=jG a {b}; simp at this; omega
           have hperm3:(c=w.tt∧((a=x.tt∧b=y.tt)∨(a=y.tt∧b=x.tt)))∨
                         (c=y.tt∧((a=x.tt∧b=w.tt)∨(a=w.tt∧b=x.tt)))∨
                         (c=x.tt∧((a=y.tt∧b=w.tt)∨(a=w.tt∧b=y.tt))):=by
             have ha:a∈({x.tt,y.tt,w.tt}:F0 ℕ):=habc ▸ by simp
             have hb:b∈({x.tt,y.tt,w.tt}:F0 ℕ):=habc ▸ by simp
             have hc':c∈({x.tt,y.tt,w.tt}:F0 ℕ):=habc ▸ by simp
             simp only [H,N] at ha hb hc'
             rcases hc' with rfl | rfl | rfl<;>rcases ha with rfl | rfl | rfl<;>rcases hb with rfl | rfl | rfl<;>
               first
               | exact absurd rfl hab
               | exact absurd rfl ha_nc
               | exact absurd rfl hb_nc
               | exact V ⟨rfl,V ⟨rfl,rfl⟩⟩
               | exact V ⟨rfl,G ⟨rfl,rfl⟩⟩
               | exact G (V ⟨rfl,V ⟨rfl,rfl⟩⟩)
               | exact G (V ⟨rfl,G ⟨rfl,rfl⟩⟩)
               | exact G (G ⟨rfl,V ⟨rfl,rfl⟩⟩)
               | exact G (G ⟨rfl,G ⟨rfl,rfl⟩⟩)
           simp only [yl,Y,H,N] at hz1 hz2
           have htz:xK=z1&&&c∨xK=z1|||c:=by
             rcases huv_pair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
             · exact hz2.1
             · rcases hz2.1 with h | h
               · left; rw [h,jr]
               · right; rw [h,jn]
           simp only [vm,zz,vy,jE,jv,yG,ye]
           have hl3:∀ p q r:ℕ,(p&&&q)&&&r=(q&&&p)&&&r∧(p|||q)|||r=(q|||p)|||r∧
               (p&&&r)&&&q=(p&&&q)&&&r∧(q&&&r)&&&p=(p&&&q)&&&r∧
               (p|||r)|||q=(p|||q)|||r∧(q|||r)|||p=(p|||q)|||r:=fun p q r=>by
             refine ⟨?_,?_,?_,?_,?_,?_⟩<;>
               (apply X; intro k; simp only [jy,jz];
                cases p.testBit k<;>cases q.testBit k<;>cases r.testBit k<;>rfl)
           rcases hperm3 with ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ | ⟨rfl,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩<;>
             rcases hz1.1 with rfl | rfl<;>rcases htz with h | h
           all_goals
             try (rw [jr y.tt x.tt] at h)
             try (rw [jn y.tt x.tt] at h)
             try (rw [jr w.tt x.tt] at h)
             try (rw [jn w.tt x.tt] at h)
             try (rw [jr w.tt y.tt] at h)
             try (rw [jn w.tt y.tt] at h)
             try (rw [(hl3 x.tt y.tt w.tt).2.2.1] at h)
             try (rw [(hl3 x.tt y.tt w.tt).2.2.2.1] at h)
             try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.1] at h)
             try (rw [(hl3 x.tt y.tt w.tt).2.2.2.2.2] at h)
             simp [← h]
         · exfalso
           rcases hok2 with ⟨u,rfl,_⟩
           have hc1:(insert z1 rest1).card=1:=by rw [hs1',jk]
           rw [O hzr1] at hc1
           have hr0:rest1.card=0:=by omega
           have hu:=jC ({a,b}:F0 ℕ) rest1
           have h2:=jG a {b}; simp at h2; omega
       · exfalso
         rcases hok1 with ⟨a,rfl,_⟩
         have hrcard:rest1.card<=1:=by
           cases u2
           · rcases hok2 with ⟨u,v,huv,rfl,_⟩
             have hc2:(insert z1 rest1).card=2:=by rw [hs1',Finset.card_pair huv]
             rw [O hzr1] at hc2; omega
           · rcases hok2 with ⟨u,rfl,_⟩
             have hc1:(insert z1 rest1).card=1:=by rw [hs1',jk]
             rw [O hzr1] at hc1; omega
         have hu:=jC ({a}:F0 ℕ) rest1; rw [jk] at hu; omega
     | _::_::_::_::_,hc,_=>simp only [ja] at hc; omega
end Soundness
section LaneSoundness
def xV (ws:L0 W) (l:ℕ):ℕ:=(ws.map fun w=>xO w.c l).sum
lemma zC {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   {ws:L0 W} (hnd:(ws.map W.tt).Nodup) (hwf:∀ w∈ws,WWF M xJ xL w)
   {l:ℕ} (hl:l < xL.length):
   xV ws l<=((ws.map W.tt).toFinset.filter (fun t=>xU (xL.getD l (0,0)).1 t=true)).card:=by
 induction ws with
 | nil=>simp [xV]
 | cons w xR ih=>
   have hnd':=jd.mp hnd
   have hwf_w:=hwf w (by simp)
   have hwf_r:∀ x∈xR,WWF M xJ xL x:=fun x hx=>hwf x (jK _ hx)
   have iht:=ih hnd'.2 hwf_r
   have ⟨hc1,hcP⟩:=(yr hwf_w).2 l hl
   simp only [xV,jw,jW,jT,xl]
   have hnm:w.tt∉(xR.map W.tt).toFinset.filter (fun t=>xU (xL.getD l (0,0)).1 t=true):=
     fun hm=>hnd'.1 (jq.mp (Y.mp hm).1)
   by_cases hf:xU (xL.getD l (0,0)).1 w.tt=true
   · simp only [hf,↓reduceIte,O hnm]; unfold xV at iht; omega
   · have hc0:xO w.c l=0:=by
       by_contra hne; exact hf (hcP (by omega))
     simp only [hf,hc0,Nat.zero_add]; exact iht
lemma zp {l1 l2:L0 W} (hp:l1.Perm l2) (l:ℕ):xV l1 l=xV l2 l:=
 (hp.map _).sum_eq
def vS (xS nt:B0) (k:ℕ):ℕ:=
 if nt then (if xS then k else 1) else 0
def vM (xS nt:B0) (u:ℕ):ℕ:=
 if xS then u else (if nt then 0 else 1)
def qn (xS:B0) (lb:ℕ):ℕ:=
 if xS then lb - 1 else 1
def yX (xS:B0) (yM:ℕ->F0 ℕ) (xL:L0 (ℕ × ℕ))
   (k:ℕ) (nt:B0) (pz:ℕ) (ws:L0 W):Prop:=
 pz < 64^xL.length∧
 ∀ l < xL.length,
   let M_l:=(xL.getD l (0,0)).1
   let lb_l:=(xL.getD l (0,0)).2
   xO pz l<=62∧
   ∃ u tu:ℕ,∃ av:F0 ℕ,
     tu<=vM xS nt u∧
     yb (yl M_l) (yR M_l) u tu (yM M_l) av∧
     (∀ w∈ws,inAvailM M_l av (w.tt&&&M_l))∧
     xO pz l+lb_l+xV ws l=32+u+k
lemma va {xS:B0} {M xK:ℕ} {yM:ℕ->F0 ℕ}
   {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hL_ok:∀ p∈xL,p.1&&&M=p.1∧xK&&&p.1≠0∧xK&&&p.1≠p.1∧
     1<=p.2∧¬ yi (yl p.1) (yR p.1) (xK&&&p.1) (p.2 - 1) (qn xS p.2) (yM p.1))
   {k t pz:ℕ} {nt:B0} {zs:L0 (B0 × ℕ)} {ws:L0 W}
   (hnd:(ws.map W.tt).Nodup) (hwf:∀ w∈ws,WWF M xJ xL w)
   (yw:yX xS yM xL k nt pz ws)
   (htr:xT (yl M) (yR M) xK zs t (ws.map W.tt).toFinset)
   (hle:zs.length<=k) (vo:t<=vS xS nt k):
   pz&&&xW xL.length=xW xL.length:=by
 rw [yA xL.length pz yw.1]
 intro l hl
 have hmem:xL.getD l (0,0)∈xL:=by
   rw [jh,jJ hl]; exact ju hl
 obtain ⟨hsub_l,ht0_l,ht1_l,hlb1,hno⟩:=hL_ok _ hmem
 obtain ⟨_,u,tu,av,htu,hr_av,hav_ws,heq⟩:=yw.2 l hl
 have hav_fs:∀ x∈(ws.map W.tt).toFinset,inAvailM (xL.getD l (0,0)).1 av (x&&&(xL.getD l (0,0)).1):=by
   intro x hx; obtain ⟨w,hw,rfl⟩:=jA.mp (jq.mp hx); exact hav_ws w hw
 obtain ⟨m,hm_le,hb_m⟩:=vO hsub_l ht0_l ht1_l zs t (ws.map W.tt).toFinset av htr hav_fs
 have hb_trim:=qu hb_m
 have hb_all:=vV hr_av hb_trim
 have hge_lb:(xL.getD l (0,0)).2<=u+m:=by
   by_contra hlt
   have hk_le:u+m<=(xL.getD l (0,0)).2 - 1:=by omega
   have ht_bnd:tu+min t m<=qn xS (xL.getD l (0,0)).2:=by
     cases xS<;>cases nt<;>simp only [vM,vS,qn,↓reduceIte,J] at htu vo ⊢<;>omega
   exact hno (buildT_mono_t (buildT_mono_k hb_all hk_le) ht_bnd)
 have hfc:=zC hnd hwf hl
 omega
lemma zu {xZ m60 xQ:ℕ} {d:B0} {xN sz ls:ℕ} {nt:B0} {pz:ℕ} {ws pre:L0 W} {a b:W}:
   ∀ (l1 acc:L0 W) (accCut:ℕ) (xY:L0 W) (c:St),
     (c∈yT xZ m60 xQ d xN sz ls nt pz ws a b (yO d a) (yO d b)
           (I accCut (yj d l1)) (qr pre (l1.reverse++acc) xY) xY false∨
      c∈yT xZ m60 xQ d xN sz ls nt pz ws a b (yO d a) (yO d b)
           (I accCut (yj d l1)) (qr pre (l1.reverse++acc) xY) xY true)->
     c∈yZ xZ m60 xQ d xN sz ls nt pz ws a (yO d a) pre (l1++(b::xY)) acc accCut:=by
 intro l1; induction l1 with
 | nil=>
   intro acc accCut xY c hc
   simp only [xB,yZ,jU,List.reverse_nil,vn,ye,xp] at hc ⊢
   rcases hc with h | h
   · exact V (V h)
   · exact V (G h)
 | cons y ys ih=>
   intro acc accCut xY c hc
   simp only [List.cons_append,yZ,jU]; right
   apply ih (y::acc) (I accCut (yO d y)) xY c
   simpa [List.reverse_cons,xq,yF,ye,xC] using hc
lemma zw {xZ m60 xQ:ℕ} {d:B0} {xN sz ls:ℕ} {nt:B0} {pz:ℕ} {ws:L0 W} {a b:W}:
   ∀ (l0 acc:L0 W) (accCut:ℕ) (l1 xY:L0 W) (c:St),
     (c∈yT xZ m60 xQ d xN sz ls nt pz ws a b (yO d a) (yO d b)
           (I (I accCut (yj d l0)) (yj d l1)) (qr (l0.reverse++acc) l1.reverse xY) xY false∨
      c∈yT xZ m60 xQ d xN sz ls nt pz ws a b (yO d a) (yO d b)
           (I (I accCut (yj d l0)) (yj d l1)) (qr (l0.reverse++acc) l1.reverse xY) xY true)->
     c∈yC xZ m60 xQ d xN sz ls nt pz ws (l0++(a::(l1++(b::xY)))) acc accCut:=by
 intro l0; induction l0 with
 | nil=>
   intro acc accCut l1 xY c hc
   simp only [xB,yC,jU,List.reverse_nil,vn,ye,xp] at hc ⊢
   left; exact zu l1 [] accCut xY c (by simpa using hc)
 | cons y ys ih=>
   intro acc accCut l1 xY c hc
   simp only [List.cons_append,yC,jU]; right
   apply ih (y::acc) (I accCut (yO d y)) l1 xY c
   simpa [List.reverse_cons,xq,yF,ye,xC] using hc
lemma qw {xS:B0} {xZ m60 xQ:ℕ} {xN sz ls pz:ℕ} {ws:L0 W} {a:W}:
   ∀ (l0 acc:L0 W) (accCut:ℕ) (xY:L0 W) (c:St),
     c∈vp xS xZ m60 xQ xN sz ls pz ws a (I accCut (yj true l0)) ((l0.reverse++acc).reverse++xY) xY->
     c∈zH xS xZ m60 xQ xN sz ls pz ws (l0++(a::xY)) acc accCut:=by
 intro l0; induction l0 with
 | nil=>
   intro acc accCut xY c hc
   simp only [xB,zH,jU,List.reverse_nil,vn,ye,xp] at hc ⊢
   left; exact hc
 | cons y ys ih=>
   intro acc accCut xY c hc
   simp only [List.cons_append,zH,jU]; right
   apply ih (y::acc) (I accCut y.s1) xY c
   simpa [List.reverse_cons,xq,yF,yO,ye,xC] using hc
lemma zj {xS:B0} {M:ℕ} {yM:ℕ->F0 ℕ}
   {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   {k:ℕ} {nt:B0} {pz:ℕ} {ws r:L0 W} {a b nw:W} (yd:B0)
   (hwf_a:WWF M xJ xL a) (hwf_b:WWF M xJ xL b)
   (hnw_tt:nw.tt=if yd then a.tt|||b.tt else a.tt&&&b.tt)
   (hnw_c:nw.c=(if yd then a.a&&&b.a else a.a|||b.a)|||(if yd then a.b|||b.b else a.b&&&b.b))
   (hz_bop:nw.tt∈yl M a.tt b.tt)
   (hperm:ws.Perm (a::b::r))
   (yw:yX xS yM xL (k+1) nt pz ws)
   (hge32:∀ l < xL.length,32<=xO pz l)
   (keepA keepB:B0):
   let pz0:=(pz+(a.c&&&b.c)) - nw.c
   let pz':=match keepA,keepB with
     | false,false=>pz0
     | true,false=>pz0 - a.c
     | false,true=>pz0 - b.c
     | true,true=>(pz0 - a.c) - b.c
   let cws:=match keepA,keepB with
     | false,false=>nw::r
     | true,false=>nw::a::r
     | false,true=>nw::b::r
     | true,true=>nw::a::b::r
   yX xS yM xL k nt pz' cws∧
   (pz0 < 64^xL.length∧∀ l < xL.length,xO pz0 l<=62∧
     xO pz0 l+xO nw.c l=xO pz l+xO (a.c&&&b.c) l):=by
 have hac_bl:=yr hwf_a
 have hbc_bl:=yr hwf_b
 have habc_lt:a.c&&&b.c < 64^xL.length:=yD hac_bl.1
 have hzc_lt:nw.c < 64^xL.length:=by
   rw [hnw_c]; cases yd<;>simp only [↓reduceIte,J]
   · exact yN (yN hwf_a.ha.1 hwf_b.ha.1) (yD hwf_a.hb.1)
   · exact yN (yD hwf_a.ha.1) (yN hwf_a.hb.1 hwf_b.hb.1)
 have hzc_le1:∀ l < xL.length,xO nw.c l<=1:=by
   intro l hl; rw [hnw_c]
   have h1:=(hwf_a.ha.2 l hl).1; have h2:=(hwf_a.hb.2 l hl).1
   have h3:=(hwf_b.ha.2 l hl).1; have h4:=(hwf_b.hb.2 l hl).1
   cases yd<;>simp only [↓reduceIte,J,yH,vi]
   · exact qt h1 h2 h3 h4
   · exact qF h1 h2 h3 h4
 have habc_le1:∀ l < xL.length,xO (a.c&&&b.c) l<=1:=by
   intro l hl; rw [yH]
   exact (zN (hac_bl.2 l hl).1 (hbc_bl.2 l hl).1).1
 have hadd:=vr xL.length pz (a.c&&&b.c) yw.1 habc_lt (fun l hl=>by
   have:=(yw.2 l hl).1; have:=habc_le1 l hl; omega)
 have hsub0:=xX xL.length (pz+(a.c&&&b.c)) nw.c hadd.1 hzc_lt (fun l hl=>by
   rw [hadd.2 l hl]; have:=hge32 l hl; have:=hzc_le1 l hl; omega)
 have hcl:=zr hwf_a hwf_b yd
 have hpz0_props:∀ l < xL.length,xO ((pz+(a.c&&&b.c)) - nw.c) l<=62∧
     31<=xO ((pz+(a.c&&&b.c)) - nw.c) l∧
     xO ((pz+(a.c&&&b.c)) - nw.c) l+xO nw.c l=xO pz l+xO (a.c&&&b.c) l:=by
   intro l hl
   rw [hsub0.2 l hl,hadd.2 l hl]
   have h62:=(yw.2 l hl).1
   have h32:=hge32 l hl
   have hcz:=hzc_le1 l hl
   have hle_cz:xO (a.c&&&b.c) l<=xO nw.c l:=by rw [hnw_c]; exact hcl l hl
   omega
 have hstep_lane:∀ l (hl:l < xL.length),
     let M_l:=(xL.getD l (0,0)).1
     let lb_l:=(xL.getD l (0,0)).2
     ∃ u' tu':ℕ,∃ av':F0 ℕ,
       tu'<=vM xS nt u'∧
       yb (yl M_l) (yR M_l) u' tu' (yM M_l) av'∧
       (∀ w∈(nw::a::b::r),inAvailM M_l av' (w.tt&&&M_l))∧
       xO ((pz+(a.c&&&b.c)) - nw.c) l+lb_l+xV (nw::r) l=32+u'+k:=by
   intro l hl
   obtain ⟨_,u,tu,av,htu,hr_av,hav_ws,heq⟩:=yw.2 l hl
   have ha_in:a∈ws:=hperm.mem_iff.mpr (by simp)
   have hb_in:b∈ws:=hperm.mem_iff.mpr (by simp)
   have hr_in:∀ x∈r,x∈ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
   have hsum_ws:xV ws l=xO a.c l+xO b.c l+xV r l:=by
     rw [zp hperm l]; simp only [xV,jw,jW]; omega
   have hsum_nwr:xV (nw::r) l=xO nw.c l+xV r l:=by
     simp only [xV,jw,jW]
   have ⟨_,_,hpz0_eq⟩:=hpz0_props l hl
   have hca1:=(hac_bl.2 l hl).1; have hcb1:=(hbc_bl.2 l hl).1
   have htu_up:tu<=vM xS nt (u+1):=by
     cases xS<;>cases nt<;>simp only [vM,↓reduceIte,J] at htu ⊢<;>omega
   by_cases hboth0:xO a.c l=0∧xO b.c l=0
   · rcases vD av (hav_ws a ha_in) (hav_ws b hb_in) hz_bop with hz_in | ⟨a',ha',b',hb',hab',hz'⟩
     · refine ⟨u+1,tu,av,htu_up,vs hr_av,?_,?_⟩
       · intro w hw; simp only [je] at hw
         rcases hw with rfl | hwa | hwb | hrw
         · exact hz_in
         · rw [hwa]; exact hav_ws a ha_in
         · rw [hwb]; exact hav_ws b hb_in
         · exact hav_ws w (hr_in w hrw)
       · have hab0:xO (a.c&&&b.c) l=0:=by rw [yH,hboth0.1,hboth0.2]; rfl
         omega
     · refine ⟨u+1,tu,insert (nw.tt&&&(xL.getD l (0,0)).1) av,htu_up,vB hr_av ha' hb' hab' hz',?_,?_⟩
       · intro w hw; simp only [je] at hw
         rcases hw with rfl | hwa | hwb | hrw
         · exact G (G (jl _ _))
         · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
           · exact V h0
           · exact G (V h1)
           · exact G (G (jp hm))
         · rw [hwb]; rcases hav_ws b hb_in with h0 | h1 | hm
           · exact V h0
           · exact G (V h1)
           · exact G (G (jp hm))
         · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
           · exact V h0
           · exact G (V h1)
           · exact G (G (jp hm))
       · have hab0:xO (a.c&&&b.c) l=0:=by rw [yH,hboth0.1,hboth0.2]; rfl
         omega
   · have hone:xO a.c l=1∨xO b.c l=1:=by omega
     have hz_in:inAvailM (xL.getD l (0,0)).1 av (nw.tt&&&(xL.getD l (0,0)).1):=by
       rcases hone with hca | hcb
       · rcases (yf _ _).mp ((hac_bl.2 l hl).2 hca) with h0 | h1
         · rw [hnw_tt]; cases yd<;>simp only [↓reduceIte,J]
           · rw [yq,h0]; left; simp
           · rw [yk,h0,xF]; exact hav_ws b hb_in
         · rw [hnw_tt]; cases yd<;>simp only [↓reduceIte,J]
           · rw [yq,h1,jr,jF,jB]; exact hav_ws b hb_in
           · rw [yk,h1,jn,yJ (by rw [jF,jB])]; right; left; rfl
       · rcases (yf _ _).mp ((hbc_bl.2 l hl).2 hcb) with h0 | h1
         · rw [hnw_tt]; cases yd<;>simp only [↓reduceIte,J]
           · rw [yq,h0]; left; simp
           · rw [yk,h0,xp]; exact hav_ws a ha_in
         · rw [hnw_tt]; cases yd<;>simp only [↓reduceIte,J]
           · rw [yq,h1,jF,jB]; exact hav_ws a ha_in
           · rw [yk,h1,yJ (by rw [jF,jB])]; right; left; rfl
     refine ⟨u,tu,av,htu,hr_av,?_,?_⟩
     · intro w hw; simp only [je] at hw
       rcases hw with rfl | hwa | hwb | hrw
       · exact hz_in
       · rw [hwa]; exact hav_ws a ha_in
       · rw [hwb]; exact hav_ws b hb_in
       · exact hav_ws w (hr_in w hrw)
     · have hrel:=(qs hca1 hcb1).2 hone
       rw [yH] at hpz0_eq
       omega
 refine ⟨?_,hsub0.1,fun l hl=>⟨(hpz0_props l hl).1,(hpz0_props l hl).2.2⟩⟩
 cases keepA<;>cases keepB
 · refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨(hpz0_props l hl).1,u',tu',av',htu',hr',fun w hw=>hav' w (by simp only [je] at hw ⊢; tauto),heq'⟩
 · have hsb:=xX xL.length ((pz+(a.c&&&b.c)) - nw.c) b.c hsub0.1 hbc_bl.1
     (fun l hl=>by have:=(hpz0_props l hl).2.1; have:=(hbc_bl.2 l hl).1; omega)
   refine ⟨hsb.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1; have hcb:=(hbc_bl.2 l hl).1
   rw [hsb.2 l hl]
   refine ⟨by omega,u',tu',av',htu',hr',fun w hw=>hav' w (by simp only [je] at hw ⊢; tauto),?_⟩
   have hsc:xV (nw::b::r) l=xO b.c l+xV (nw::r) l:=by
     simp only [xV,jw,jW]; omega
   dsimp only at heq' ⊢; rw [hsc]; omega
 · have hsa:=xX xL.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
     (fun l hl=>by have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1; have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl]
   refine ⟨by omega,u',tu',av',htu',hr',fun w hw=>hav' w (by simp only [je] at hw ⊢; tauto),?_⟩
   have hsc:xV (nw::a::r) l=xO a.c l+xV (nw::r) l:=by
     simp only [xV,jw,jW]; omega
   dsimp only at heq' ⊢; rw [hsc]; omega
 · have hsa:=xX xL.length ((pz+(a.c&&&b.c)) - nw.c) a.c hsub0.1 hac_bl.1
     (fun l hl=>by have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; omega)
   have hsab:=xX xL.length (((pz+(a.c&&&b.c)) - nw.c) - a.c) b.c hsa.1 hbc_bl.1
     (fun l hl=>by rw [hsa.2 l hl]; have:=(hpz0_props l hl).2.1; have:=(hac_bl.2 l hl).1; have:=(hbc_bl.2 l hl).1; omega)
   refine ⟨hsab.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(hpz0_props l hl).1; have h31:=(hpz0_props l hl).2.1
   have hca:=(hac_bl.2 l hl).1; have hcb:=(hbc_bl.2 l hl).1
   rw [hsab.2 l hl,hsa.2 l hl]
   refine ⟨by omega,u',tu',av',htu',hr',hav',?_⟩
   have hsc:xV (nw::a::b::r) l=xO a.c l+xO b.c l+xV (nw::r) l:=by
     simp only [xV,jw,jW]; omega
   dsimp only at heq' ⊢; rw [hsc]; omega
lemma zi {xS:B0} {M:ℕ} {yM:ℕ->F0 ℕ}
   {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hL_sub:∀ p∈xL,p.1&&&M=p.1)
   {k pz:ℕ} {ws r:L0 W} {a nw:W}
   (hwf_a:WWF M xJ xL a)
   (hnw_tt:nw.tt=M^^^a.tt) (hnw_c:nw.c=a.c)
   (hz_uop:nw.tt∈yR M a.tt)
   (hperm:ws.Perm (a::r))
   (yw:yX xS yM xL (k+1) true pz ws)
   (hge32:∀ l < xL.length,32<=xO pz l)
   (keepA:B0):
   let pz0:=pz - a.c
   let pz':=if keepA then pz0 - a.c else pz0
   let cws:=if keepA then nw::a::r else nw::r
   yX xS yM xL k xS pz' cws∧
   (pz0 < 64^xL.length∧∀ l < xL.length,xO pz0 l<=62∧xO pz0 l=xO pz l - xO a.c l):=by
 have hac_bl:=yr hwf_a
 have hsub0:=xX xL.length pz a.c yw.1 hac_bl.1 (fun l hl=>by
   have:=hge32 l hl; have:=(hac_bl.2 l hl).1; omega)
 have hstep_lane:∀ l (hl:l < xL.length),
     let M_l:=(xL.getD l (0,0)).1
     let lb_l:=(xL.getD l (0,0)).2
     ∃ u' tu':ℕ,∃ av':F0 ℕ,
       tu'<=vM xS xS u'∧
       yb (yl M_l) (yR M_l) u' tu' (yM M_l) av'∧
       (∀ w∈(nw::a::r),inAvailM M_l av' (w.tt&&&M_l))∧
       xO (pz - a.c) l+lb_l+xV (nw::r) l=32+u'+k:=by
   intro l hl
   have hmem:xL.getD l (0,0)∈xL:=by
     rw [jh,jJ hl]; exact ju hl
   obtain ⟨_,u,tu,av,htu,hr_av,hav_ws,heq⟩:=yw.2 l hl
   have ha_in:a∈ws:=hperm.mem_iff.mpr (by simp)
   have hr_in:∀ x∈r,x∈ws:=fun x hx=>hperm.mem_iff.mpr (by simp [hx])
   have hsum_ws:xV ws l=xO a.c l+xV r l:=by
     rw [zp hperm l]; simp only [xV,jw,jW]
   have hsum_nwr:xV (nw::r) l=xO a.c l+xV r l:=by
     simp only [xV,jw,jW,hnw_c]
   have hca1:=(hac_bl.2 l hl).1; have h32:=hge32 l hl
   rw [hsub0.2 l hl]
   have htu_stay:tu<=vM xS xS u:=by
     cases xS<;>simp only [vM,↓reduceIte,J] at htu ⊢<;>omega
   have htu_noop:tu<=vM xS xS (u+1):=by
     cases xS<;>simp only [vM,↓reduceIte,J] at htu ⊢<;>omega
   have htu_inc:tu+1<=vM xS xS (u+1):=by
     cases xS<;>simp only [vM,↓reduceIte,J] at htu ⊢<;>omega
   by_cases hca0:xO a.c l=0
   · rcases vE (hL_sub _ hmem) av (hav_ws a ha_in) hz_uop with hz_in | ⟨a',ha',hz'⟩
     · refine ⟨u+1,tu,av,htu_noop,vs hr_av,?_,by omega⟩
       intro w hw; simp only [je] at hw
       rcases hw with rfl | hwa | hrw
       · exact hz_in
       · rw [hwa]; exact hav_ws a ha_in
       · exact hav_ws w (hr_in w hrw)
     · refine ⟨u+1,tu+1,insert (nw.tt&&&(xL.getD l (0,0)).1) av,htu_inc,vC hr_av ha' hz',?_,by omega⟩
       intro w hw; simp only [je] at hw
       rcases hw with rfl | hwa | hrw
       · exact G (G (jl _ _))
       · rw [hwa]; rcases hav_ws a ha_in with h0 | h1 | hm
         · exact V h0
         · exact G (V h1)
         · exact G (G (jp hm))
       · rcases hav_ws w (hr_in w hrw) with h0 | h1 | hm
         · exact V h0
         · exact G (V h1)
         · exact G (G (jp hm))
   · have hca1':xO a.c l=1:=by omega
     have hz_in:inAvailM (xL.getD l (0,0)).1 av (nw.tt&&&(xL.getD l (0,0)).1):=by
       rw [hnw_tt,vc (hL_sub _ hmem)]
       rcases (yf _ _).mp ((hac_bl.2 l hl).2 hca1') with h0 | h1
       · right; left; rw [h0,Nat.xor_zero]
       · left; rw [h1,xE]
     refine ⟨u,tu,av,htu_stay,hr_av,?_,by omega⟩
     intro w hw; simp only [je] at hw
     rcases hw with rfl | hwa | hrw
     · exact hz_in
     · rw [hwa]; exact hav_ws a ha_in
     · exact hav_ws w (hr_in w hrw)
 refine ⟨?_,hsub0.1,fun l hl=>⟨by rw [hsub0.2 l hl]; have:=(yw.2 l hl).1; omega,hsub0.2 l hl⟩⟩
 cases keepA<;>simp only [↓reduceIte,J]
 · refine ⟨hsub0.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   exact ⟨by rw [hsub0.2 l hl]; have:=(yw.2 l hl).1; omega,u',tu',av',htu',hr',
     fun w hw=>hav' w (by simp only [je] at hw ⊢; tauto),heq'⟩
 · have hsa:=xX xL.length (pz - a.c) a.c hsub0.1 hac_bl.1
     (fun l hl=>by rw [hsub0.2 l hl]; have:=hge32 l hl; have:=(hac_bl.2 l hl).1; omega)
   refine ⟨hsa.1,fun l hl=>?_⟩
   obtain ⟨u',tu',av',htu',hr',hav',heq'⟩:=hstep_lane l hl
   have h62:=(yw.2 l hl).1; have h32:=hge32 l hl; have hca:=(hac_bl.2 l hl).1
   rw [hsa.2 l hl,hsub0.2 l hl]
   refine ⟨by omega,u',tu',av',htu',hr',hav',?_⟩
   have hsc:xV (nw::a::r) l=xO a.c l+xV (nw::r) l:=by
     simp only [xV,jw,jW]; omega
   rw [hsub0.2 l hl] at heq'
   omega
lemma qR {xS:B0} {M xK:ℕ} {yM:ℕ->F0 ℕ}
   {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false)
   (hL_ok:∀ p∈xL,p.1&&&M=p.1∧xK&&&p.1≠0∧xK&&&p.1≠p.1∧
     1<=p.2∧¬ yi (yl p.1) (yR p.1) (xK&&&p.1) (p.2 - 1) (qn xS p.2) (yM p.1))
   {k ls t pz:ℕ} {nt:B0} {zs:L0 (B0 × ℕ)} {ws:L0 W}
   (hnd:(ws.map W.tt).Nodup) (hwf:∀ w∈ws,WWF M xJ xL w)
   (yw:yX xS yM xL (k+3) nt pz ws)
   (zh:yI (yl M) (yR M) xK ls zs t (ws.map W.tt).toFinset)
   (hle:zs.length<=k+3) (vo:t<=vS xS nt (k+3)) (hng:ws.map W.tt≠[xK]):
   ∃ c∈kidsL xS M (2^xJ.length - 1) (xW xL.length) (k+2) ⟨ls,nt,pz,ws⟩,
     ∃ zs' t',zs'.length<=k+2∧t'<=vS xS c.nt (k+2)∧
       (c.ws.map W.tt).Nodup∧(∀ w∈c.ws,WWF M xJ xL w)∧
       yX xS yM xL (k+2) c.nt c.pz c.ws∧
       yI (yl M) (yR M) xK c.ls zs' t' (c.ws.map W.tt).toFinset:=by
 have htr:=yp zh
 cases zs with
 | nil=>
   obtain ⟨x,rfl,hx⟩:=yS hnd zh
   exact absurd (by simp [hx]) hng
 | cons p zs'=>
   rcases p with ⟨vh,z⟩
   have hle':zs'.length<=k+2:=by simp only [ja] at hle; omega
   have hge32:∀ l < xL.length,32<=xO pz l:=
     (yA xL.length pz yw.1).mp (va hL_ok hnd hwf yw htr hle vo)
   let m60:=2^xJ.length - 1
   let gd:=xW xL.length
   cases vh with
   | false=>
     rcases zh with ⟨s',⟨A,xR,⟨a_tt,b_tt,hab_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
     have htl_por_trim:=vU htl_por
     let t':=min t zs'.length
     have ht'_le:t'<=vS xS nt (k+2):=by
       cases xS<;>cases nt<;>simp only [vS,↓reduceIte,J] at vo ⊢<;>omega
     have htl_tr:=yp htl_por_trim
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have htr_card:=yc htl_tr
     rw [O hzr] at htr_card
     have hmem_chk:∀ (vY vX:B0) (cls cpz:ℕ) (cws:L0 W),
         (cws.map W.tt).Nodup->(∀ w∈cws,WWF M xJ xL w)->
         (cws.map W.tt).toFinset=insert z xR->
         (vY=true->t'=0∨cws.length=k+3)->(vX=true->cws.length=k+2)->
         ⟨cls,nt,cpz,cws⟩∈vv m60 vY vX cls nt cpz cws:=by
       intro vY vX cls cpz cws hnc hwfc hfc hT hS
       unfold vv; cases vY
       · simp only [J,↓reduceIte]
         cases vX
         · simp
         · have hd:=vq hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
           simp [hd,m60]
       · have h0:=yn hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
         simp [h0,m60]
     have ha_mem:a_tt∈ws.map W.tt:=jq.mp (hs ▸ jx _ (by simp))
     have hb_mem:b_tt∈ws.map W.tt:=jq.mp (hs ▸ jx _ (by simp))
     obtain ⟨wa,hwa_in,rfl⟩:=jA.mp ha_mem
     obtain ⟨wb,hwb_in,rfl⟩:=jA.mp hb_mem
     have hwab:wa≠wb:=fun he=>hab_tt (congrArg W.tt he)
     have go:∀ {d:B0} {a b:W} {l0 l1 xY:L0 W},
         ws=l0++(a::(l1++(b::xY)))->
         (ws.map W.tt).toFinset=({a.tt,b.tt}:F0 ℕ) ∪ xR->
         z∈yl M a.tt b.tt->
         (ls=0∨ls=a.tt∨ls=b.tt∨ls < z)->
         (∀ cws:L0 W,(cws.map W.tt).Nodup->(∀ w∈cws,WWF M xJ xL w)->
           (cws.map W.tt).toFinset=insert z xR->yj d cws=m60)->
         ∃ c∈yC M m60 gd d (k+3) ws.length ls nt pz ws ws [] 0,
           ∃ zs1 t1,zs1.length<=k+2∧t1<=vS xS c.nt (k+2)∧
             (c.ws.map W.tt).Nodup∧(∀ w∈c.ws,WWF M xJ xL w)∧
             yX xS yM xL (k+2) c.nt c.pz c.ws∧
             yI (yl M) (yR M) xK c.ls zs1 t1 (c.ws.map W.tt).toFinset:=by
       intro d a b l0 l1 xY hws hset hz' hpor_ab hcut_c
       let r:=l0++l1++xY
       have hperm:ws.Perm (a::b::r):=by
         rw [hws]
         have p1:(l0++(a::(l1++(b::xY)))).Perm (a::(l0++(l1++(b::xY)))):=List.perm_middle
         have p2:(l0++(l1++(b::xY))).Perm (b::(l0++l1++xY)):=by
           simpa [xq] using (List.perm_middle (l₁:=l0++l1) (a:=b) (l₂:=xY))
         exact p1.trans (p2.cons a)
       have hnd_abr:((a::b::r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp hnd
       have ha_nr:a.tt∉r.map W.tt:=fun hm=>(jd.mp hnd_abr).1 (jK _ hm)
       have hb_nr:b.tt∉r.map W.tt:=(jd.mp (jd.mp hnd_abr).2).1
       have hr_nd:(r.map W.tt).Nodup:=(jd.mp (jd.mp hnd_abr).2).2
       have hab':a.tt≠b.tt:=fun he=>(jd.mp hnd_abr).1 (by simp [he])
       have hr_len:ws.length=r.length+2:=by simpa using hperm.length_eq
       have hwf_a:WWF M xJ xL a:=hwf a (hperm.mem_iff.mpr (by simp))
       have hwf_b:WWF M xJ xL b:=hwf b (hperm.mem_iff.mpr (by simp))
       have hwf_r:∀ w∈r,WWF M xJ xL w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
       have hz_props:=Y.mp hz'
       have hfr:yQ M z ws=true:=
         zo hz_props.2.1 hz_props.2.2 (fun hm=>hout (jq.mpr hm))
       have hpor_b:qv ls a.tt b.tt z=true:=am ls a.tt b.tt z hpor_ab
       have hz_op:∃ yd:B0,z=if yd then a.tt|||b.tt else a.tt&&&b.tt:=by
         simp only [H,N] at hz_props
         rcases hz_props.1 with h | h
         · exact ⟨false,h⟩
         · exact ⟨true,h⟩
       obtain ⟨yd,hz_eq⟩:=hz_op
       let zlo:=if yd then a.lo|||b.lo else a.lo&&&b.lo
       let zhi:=if yd then a.hi|||b.hi else a.hi&&&b.hi
       let zs1:=zlo^^^zhi
       let zs0:=zlo&&&zs1
       let za:=if yd then a.a&&&b.a else a.a|||b.a
       let zb:=if yd then a.b|||b.b else a.b&&&b.b
       let zc:=za|||zb
       let nw:W:=⟨z,zlo,zhi,zs0,zs1,za,zb,zc⟩
       have hwf_nw:WWF M xJ xL nw:=by
         cases yd<;>simp only [↓reduceIte,J] at hz_eq zlo zhi zs1 zs0 za zb zc nw ⊢
         · subst hz_eq; exact au hwf_a hwf_b
         · subst hz_eq; exact aI hwf_a hwf_b
       have henne:∀ v,v∈r.map W.tt↔v∈xR∧v≠a.tt∧v≠b.tt:=by
         intro v
         have hbase:(ws.map W.tt).toFinset=insert a.tt (insert b.tt (r.map W.tt).toFinset):=by
           ext x; simp [(hperm.map W.tt).mem_iff]
         have he:v∈insert a.tt (insert b.tt (r.map W.tt).toFinset)↔v∈({a.tt,b.tt}:F0 ℕ) ∪ xR:=by
           rw [← hbase,← hset]
         simp only [H,xj,N,jq] at he
         constructor
         · intro hv
           have h1:v≠a.tt:=fun h=>ha_nr (h ▸ hv)
           have h2:v≠b.tt:=fun h=>hb_nr (h ▸ hv)
           rcases he.mp (G (G hv)) with (h | h) | hr
           · exact absurd h h1
           · exact absurd h h2
           · exact ⟨hr,h1,h2⟩
         · rintro ⟨hv,h1,h2⟩
           rcases he.mpr (G hv) with h | h | hr
           · exact absurd h h1
           · exact absurd h h2
           · exact hr
       let keepA:B0:=decide (a.tt∈xR)
       let keepB:B0:=decide (b.tt∈xR)
       let pz0:=(pz+(a.c&&&b.c)) - nw.c
       have hli:=zj (nw:=nw) yd hwf_a hwf_b hz_eq rfl hz' hperm yw hge32 keepA keepB
       have hstep_inv:=hli.1
       have hpz0_lt:=hli.2.1
       have h_cws_def:∃ cws cpz,
           cws=(match keepA,keepB with | false,false=>nw::r | true,false=>nw::a::r | false,true=>nw::b::r | true,true=>nw::a::b::r)∧
           cpz=(match keepA,keepB with | false,false=>pz0 | true,false=>pz0 - a.c | false,true=>pz0 - b.c | true,true=>(pz0 - a.c) - b.c)∧
           (cws.map W.tt).Nodup∧(∀ w∈cws,WWF M xJ xL w)∧
           (cws.map W.tt).toFinset=insert z xR∧cws.length<=k+3:=by
         have hz_nr:z∉r.map W.tt:=fun hm=>hzr (henne z |>.mp hm).1
         have hz_na:z≠a.tt:=fun he=>hout (hset ▸ by simp [he])
         have hz_nb:z≠b.tt:=fun he=>hout (hset ▸ by simp [he])
         cases hka:keepA<;>cases hkb:keepB
         · have ha':a.tt∉xR:=by simpa [keepA] using hka
           have hb':b.tt∉xR:=by simpa [keepB] using hkb
           have hnd_c:((nw::r).map W.tt).Nodup:=jd.mpr ⟨hz_nr,hr_nd⟩
           have hfs_c:((nw::r).map W.tt).toFinset=insert z xR:=by
             ext v; simp only [jw,jT,H,jq,henne,nw]
             constructor
             · rintro (rfl | ⟨hv,_,_⟩); exact V rfl; exact G hv
             · rintro (rfl | hv); exact V rfl
               exact G ⟨hv,fun h=>ha' (h ▸ hv),fun h=>hb' (h ▸ hv)⟩
           have hlen_c:(nw::r).length<=k+3:=by
             rw [← jm W.tt,← jb hnd_c,hfs_c,O hzr]; omega
           exact ⟨nw::r,pz0,rfl,rfl,hnd_c,fun w hw=>by rcases je.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw,hfs_c,hlen_c⟩
         · have ha':a.tt∉xR:=by simpa [keepA] using hka
           have hb':b.tt∈xR:=by simpa [keepB] using hkb
           have hnd_c:((nw::b::r).map W.tt).Nodup:=
             jd.mpr ⟨by simp [nw,hz_nb,hz_nr],jd.mpr ⟨hb_nr,hr_nd⟩⟩
           have hfs_c:((nw::b::r).map W.tt).toFinset=insert z xR:=by
             ext v; simp only [jw,jT,H,jq,henne,nw]
             constructor
             · rintro (rfl | rfl | ⟨hv,_,_⟩); exact V rfl; exact G hb'; exact G hv
             · rintro (rfl | hv); exact V rfl
               by_cases h2:v=b.tt
               · exact G (V h2)
               · exact G (G ⟨hv,fun h=>ha' (h ▸ hv),h2⟩)
           have hlen_c:(nw::b::r).length<=k+3:=by
             rw [← jm W.tt,← jb hnd_c,hfs_c,O hzr]; omega
           exact ⟨nw::b::r,pz0 - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases je.mp hw with rfl | hw; exact hwf_nw; rcases je.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw,hfs_c,hlen_c⟩
         · have ha':a.tt∈xR:=by simpa [keepA] using hka
           have hb':b.tt∉xR:=by simpa [keepB] using hkb
           have hnd_c:((nw::a::r).map W.tt).Nodup:=
             jd.mpr ⟨by simp [nw,hz_na,hz_nr],jd.mpr ⟨ha_nr,hr_nd⟩⟩
           have hfs_c:((nw::a::r).map W.tt).toFinset=insert z xR:=by
             ext v; simp only [jw,jT,H,jq,henne,nw]
             constructor
             · rintro (rfl | rfl | ⟨hv,_,_⟩); exact V rfl; exact G ha'; exact G hv
             · rintro (rfl | hv); exact V rfl
               by_cases h1:v=a.tt
               · exact G (V h1)
               · exact G (G ⟨hv,h1,fun h=>hb' (h ▸ hv)⟩)
           have hlen_c:(nw::a::r).length<=k+3:=by
             rw [← jm W.tt,← jb hnd_c,hfs_c,O hzr]; omega
           exact ⟨nw::a::r,pz0 - a.c,rfl,rfl,hnd_c,fun w hw=>by rcases je.mp hw with rfl | hw; exact hwf_nw; rcases je.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw,hfs_c,hlen_c⟩
         · have ha':a.tt∈xR:=by simpa [keepA] using hka
           have hb':b.tt∈xR:=by simpa [keepB] using hkb
           have hnd_c:((nw::a::b::r).map W.tt).Nodup:=
             jd.mpr ⟨by simp [nw,hz_na,hz_nb,hz_nr],jd.mpr ⟨by simp [hab',ha_nr],jd.mpr ⟨hb_nr,hr_nd⟩⟩⟩
           have hfs_c:((nw::a::b::r).map W.tt).toFinset=insert z xR:=by
             ext v; simp only [jw,jT,H,jq,henne,nw]
             constructor
             · rintro (rfl | rfl | rfl | ⟨hv,_,_⟩); exact V rfl; exact G ha'; exact G hb'; exact G hv
             · rintro (rfl | hv); exact V rfl
               by_cases h1:v=a.tt
               · exact G (V h1)
               · by_cases h2:v=b.tt
                 · exact G (G (V h2))
                 · exact G (G (G ⟨hv,h1,h2⟩))
           have hlen_c:(nw::a::b::r).length<=k+3:=by
             rw [← jm W.tt,← jb hnd_c,hfs_c,O hzr]; omega
           exact ⟨nw::a::b::r,(pz0 - a.c) - b.c,rfl,rfl,hnd_c,fun w hw=>by rcases je.mp hw with rfl | hw; exact hwf_nw; rcases je.mp hw with rfl | hw; exact hwf_a; rcases je.mp hw with rfl | hw; exact hwf_b; exact hwf_r w hw,hfs_c,hlen_c⟩
       obtain ⟨cws,cpz,hcws_eq,hcpz_eq,hnc,hwfc,hfc,hlen_c⟩:=h_cws_def
       have hstep_inv':yX xS yM xL (k+2) nt cpz cws:=by rw [hcws_eq,hcpz_eq]; exact hstep_inv
       have hcpz_gd:cpz&&&gd=gd:=va hL_ok hnc hwfc hstep_inv' (hfc ▸ htl_tr) hle' ht'_le
       have hpz0_gd:pz0&&&gd=gd:=by
         rw [yA xL.length pz0 hpz0_lt]
         intro l hl
         have h32c:=(yA xL.length cpz hstep_inv'.1).mp hcpz_gd l hl
         have hsub_le:xO cpz l<=xO pz0 l:=by
           rw [hcpz_eq]
           have hac_bl:=yr hwf_a; have hbc_bl:=yr hwf_b
           have h31:∀ j < xL.length,31<=xO pz0 j:=by
             intro j hj
             have hq:xO pz0 j+xO nw.c j=xO pz j+xO (a.c&&&b.c) j:=(hli.2.2 j hj).2
             have:=hge32 j hj; have:=(yr hwf_nw).2 j hj |>.1; omega
           cases keepA<;>cases keepB
           · exact le_refl _
           · rw [(xX xL.length pz0 b.c hpz0_lt hbc_bl.1 (fun j hj=>by
               have:=h31 j hj; have:=(hbc_bl.2 j hj).1; omega)).2 l hl]; omega
           · rw [(xX xL.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
               have:=h31 j hj; have:=(hac_bl.2 j hj).1; omega)).2 l hl]; omega
           · have hsa:=xX xL.length pz0 a.c hpz0_lt hac_bl.1 (fun j hj=>by
               have:=h31 j hj; have:=(hac_bl.2 j hj).1; omega)
             have hsab:=xX xL.length (pz0 - a.c) b.c hsa.1 hbc_bl.1 (fun j hj=>by
               rw [hsa.2 j hj]; have:=h31 j hj; have:=(hac_bl.2 j hj).1; have:=(hbc_bl.2 j hj).1; omega)
             rw [hsab.2 l hl,hsa.2 l hl]; omega
         omega
       have ay:yj d cws=m60:=hcut_c cws hnc hwfc hfc
       have hbase_cut:I (I (I 0 (yj d l0)) (yj d l1)) (yj d xY)=yj d r:=by
         simp [r,zI,xC]
       have hbin:⟨z,nt,cpz,cws⟩∈yT M m60 gd d (k+3) ws.length ls nt pz ws a b (yO d a) (yO d b)
           (I (I 0 (yj d l0)) (yj d l1)) r xY yd:=by
         unfold yT
         have hpor':qv ls a.tt b.tt (if yd then I a.tt b.tt else U a.tt b.tt)=true:=by
           cases yd<;>simp only [↓reduceIte,J] at hz_eq ⊢<;>simpa [yG,ye,← hz_eq] using hpor_b
         have hfr':yQ M (if yd then I a.tt b.tt else U a.tt b.tt) ws=true:=by
           cases yd<;>simp only [↓reduceIte,J] at hz_eq ⊢<;>simpa [yG,ye,← hz_eq] using hfr
         simp only [hpor',jt,J,↓reduceIte,hfr']
         have hcond_pz0:F (U pz0 gd) gd=true:=jv.mpr hpz0_gd
         have hbase_eq:I (I (I (I 0 (yj d l0)) (yj d l1)) (yj d xY)) (if d then zs1 else zs0)=
             yO d nw|||yj d r:=by
           rw [hbase_cut,ye,jn]; cases d<;>rfl
         have hnw_eq:(⟨if yd then I a.tt b.tt else U a.tt b.tt,
             if yd then I a.lo b.lo else U a.lo b.lo,
             if yd then I a.hi b.hi else U a.hi b.hi,
             U (if yd then I a.lo b.lo else U a.lo b.lo) (jH (if yd then I a.lo b.lo else U a.lo b.lo) (if yd then I a.hi b.hi else U a.hi b.hi)),
             jH (if yd then I a.lo b.lo else U a.lo b.lo) (if yd then I a.hi b.hi else U a.hi b.hi),
             if yd then U a.a b.a else I a.a b.a,
             if yd then I a.b b.b else U a.b b.b,
             I (if yd then U a.a b.a else I a.a b.a) (if yd then I a.b b.b else U a.b b.b)⟩:W)=nw:=by
           cases yd<;>simp [nw,hz_eq,zlo,zhi,zs1,zs0,za,zb,zc]
         have hz_if:(if yd then I a.tt b.tt else U a.tt b.tt)=z:=by
           cases yd<;>simp [hz_eq]
         have hpz0_if:js (xG pz (U a.c b.c)) (I (if yd then U a.a b.a else I a.a b.a) (if yd then I a.b b.b else U a.b b.b))=pz0:=by
           cases yd<;>rfl
         simp only [hpz0_if,hcond_pz0,jt,J,↓reduceIte]
         have hbase_if:I (I (I (I 0 (yj d l0)) (yj d l1)) (yj d xY))
             (if d then jH (if yd then I a.lo b.lo else U a.lo b.lo) (if yd then I a.hi b.hi else U a.hi b.hi)
              else U (if yd then I a.lo b.lo else U a.lo b.lo) (jH (if yd then I a.lo b.lo else U a.lo b.lo) (if yd then I a.hi b.hi else U a.hi b.hi)))=
             yO d nw|||yj d r:=by
           cases yd<;>simpa [zlo,zhi,zs1,zs0,yG,ye,zE] using hbase_eq
         rw [hnw_eq,hz_if,hbase_if]
         simp only [jU]
         cases hka:keepA<;>cases hkb:keepB<;>simp only [hka,hkb] at hcws_eq hcpz_eq
         · subst hcws_eq; subst hcpz_eq
           left; left; left
           have hle_b:jD (js ws.length 1) (k+3)=true:=xc.mpr (by change ws.length - 1<=k+3; simp at hlen_c; omega)
           have hcut_b:F (yO d nw|||yj d r) m60=true:=by simpa [jv,yF] using ay
           simp only [hle_b,hcut_b,xn,↓reduceIte]
           exact hmem_chk false (d&&F ws.length (k+3)) z pz0 (nw::r) hnc hwfc hfc (by simp)
             (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
         · subst hcws_eq; subst hcpz_eq
           left; right
           have hle_b:jD ws.length (k+3)=true:=xc.mpr (by simp at hlen_c; omega)
           have hgd_b:F (U (js pz0 b.c) gd) gd=true:=jv.mpr hcpz_gd
           have hcut_b:F (I (yO d nw|||yj d r) (yO d b)) m60=true:=by
             rw [jv,ye,← ay,yF,yF]
             apply X; intro i; simp only [jz]
             cases (yO d nw).testBit i<;>cases (yj d r).testBit i<;>cases (yO d b).testBit i<;>rfl
           simp only [hle_b,hgd_b,hcut_b,xn,↓reduceIte]
           exact hmem_chk (d&&F ws.length (k+3)) (d&&F (jc ws.length) (k+3)) z (pz0 - b.c) (nw::b::r) hnc hwfc hfc
             (fun h=>G (by have heq:=jv.mp (jI.mp h).2; simp; omega))
             (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
         · subst hcws_eq; subst hcpz_eq
           left; left; right
           have hle_b:jD ws.length (k+3)=true:=xc.mpr (by simp at hlen_c; omega)
           have hgd_b:F (U (js pz0 a.c) gd) gd=true:=jv.mpr hcpz_gd
           have hcut_b:F (I (yO d nw|||yj d r) (yO d a)) m60=true:=by
             rw [jv,ye,← ay,yF,yF]
             apply X; intro i; simp only [jz]
             cases (yO d nw).testBit i<;>cases (yj d r).testBit i<;>cases (yO d a).testBit i<;>rfl
           simp only [hle_b,hgd_b,hcut_b,xn,↓reduceIte]
           exact hmem_chk (d&&F ws.length (k+3)) (d&&F (jc ws.length) (k+3)) z (pz0 - a.c) (nw::a::r) hnc hwfc hfc
             (fun h=>G (by have heq:=jv.mp (jI.mp h).2; simp; omega))
             (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
         · subst hcws_eq; subst hcpz_eq
           right
           have hle_b:jD (jc ws.length) (k+3)=true:=xc.mpr (by simp at hlen_c; omega)
           have hgd_b:F (U (js (js pz0 a.c) b.c) gd) gd=true:=jv.mpr hcpz_gd
           simp only [hle_b,hgd_b,xn,↓reduceIte]
           exact hmem_chk (d&&F (jc ws.length) (k+3)) (d&&F (jc (jc ws.length)) (k+3)) z ((pz0 - a.c) - b.c) (nw::a::b::r) hnc hwfc hfc
             (fun h=>G (by have heq:=jv.mp (jI.mp h).2; simp; omega))
             (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
       have hmem_out:⟨z,nt,cpz,cws⟩∈yC M m60 gd d (k+3) ws.length ls nt pz ws ws [] 0:=by
         have htmp:⟨z,nt,cpz,cws⟩∈yC M m60 gd d (k+3) ws.length ls nt pz ws (l0++(a::(l1++(b::xY)))) [] 0:=by
           apply zw l0 [] 0 l1 xY ⟨z,nt,cpz,cws⟩
           have hrEq:qr (l0.reverse++[]) l1.reverse xY=r:=by simp [qr,r]
           rw [hrEq]
           cases yd
           · exact V hbin
           · exact G hbin
         rwa [← hws] at htmp
       exact ⟨⟨z,nt,cpz,cws⟩,hmem_out,zs',t',hle',ht'_le,hnc,hwfc,hstep_inv',hfc ▸ htl_por_trim⟩
     have hpor_pair:ls=0∨ls=wa.tt∨ls=wb.tt∨ls < z:=by
       rcases hpor_c with h0 | hm | hlt
       · exact V h0
       · simp only [H,N] at hm
         rcases hm with h | h
         · exact G (V h)
         · exact G (G (V h))
       · exact G (G (G hlt))
     unfold kidsL; simp only [qU]
     cases hnt:nt
     · simp only [xi,↓reduceIte]
       have ht0:t=0:=by simp [vS,hnt] at vo; omega
       have ht'0:t'=0:=by simp [t',ht0]
       have hcut0:F (yj false ws) (2^xJ.length - 1)=true:=
         jv.mpr (yn hp hnd hwf htr hle (V ht0))
       simp only [hcut0,↓reduceIte]
       have hcut_child:∀ (cws:L0 W),(cws.map W.tt).Nodup->(∀ w∈cws,WWF M xJ xL w)->
           (cws.map W.tt).toFinset=insert z xR->yj false cws=m60:=
         fun cws hnc hwfc hfc=>yn hp hnc hwfc (hfc ▸ htl_tr) hle' (V ht'0)
       obtain ⟨l0,l1,xY,hws | hws⟩:=zZ hwa_in hwb_in hwab
       · simpa only [m60,gd,hnt] using go hws hs hz hpor_pair hcut_child
       · simpa only [m60,gd,hnt] using go hws (by rw [hs,xu]) (zP M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
     · simp only [jt,J,↓reduceIte]
       split_ifs with htight hcut0
       · have hlen_t:ws.length=k+4:=jv.mp htight
         have hcut_child:∀ (cws:L0 W),(cws.map W.tt).Nodup->(∀ w∈cws,WWF M xJ xL w)->
             (cws.map W.tt).toFinset=insert z xR->yj false cws=m60:=by
           intro cws hnc hwfc hfc
           have hwr:ws.length<=xR.card+2:=by
             rw [← jm W.tt,← jb hnd,hs]
             have h1:=jC ({wa.tt,wb.tt}:F0 ℕ) xR
             have h2:=jG wa.tt {wb.tt}; simp at h2; omega
           have hclen:cws.length=k+3:=by
             rw [← jm W.tt,← jb hnc,hfc,O hzr]; omega
           exact yn hp hnc hwfc (hfc ▸ htl_tr) hle' (G hclen)
         obtain ⟨l0,l1,xY,hws | hws⟩:=zZ hwa_in hwb_in hwab
         · simpa only [m60,gd,hnt] using go hws hs hz hpor_pair hcut_child
         · simpa only [m60,gd,hnt] using go hws (by rw [hs,xu]) (zP M wa.tt wb.tt ▸ hz) (by tauto) hcut_child
       · exfalso
         have h0:=yn hp hnd hwf htr hle (G (jv.mp htight))
         simp [h0] at hcut0
       · obtain ⟨l0,l1,xY,hws | hws⟩:=zZ hwa_in hwb_in hwab
         · obtain ⟨c,hc,rest_ex⟩:=go hws hs hz hpor_pair (fun _ _ hwfc hfc=>yU hp hwfc (hfc ▸ htl_tr))
           exact ⟨c,List.mem_append_left _ (by simpa only [m60,gd,hnt] using hc),rest_ex⟩
         · obtain ⟨c,hc,rest_ex⟩:=go hws (by rw [hs,xu]) (zP M wa.tt wb.tt ▸ hz) (by tauto)
             (fun _ _ hwfc hfc=>yU hp hwfc (hfc ▸ htl_tr))
           exact ⟨c,List.mem_append_left _ (by simpa only [m60,gd,hnt] using hc),rest_ex⟩
   | true=>
     rcases zh with ⟨ht1,s',⟨A,xR,⟨a_tt,rfl,hz⟩,hpor_c,hout,hs,rfl⟩,htl_por⟩
     have hnt_t:nt=true:=by
       cases nt
       · simp [vS] at vo; omega
       · rfl
     subst hnt_t
     have htl_por_trim:=vU htl_por
     let t':=min (t - 1) zs'.length
     have ht'_le:t'<=vS xS xS (k+2):=by
       cases xS<;>simp only [vS,↓reduceIte,J] at vo ⊢<;>omega
     have htl_tr:=yp htl_por_trim
     have hzr:z∉xR:=fun hm=>hout (hs ▸ jj _ hm)
     have htr_card:=yc htl_tr
     rw [O hzr] at htr_card
     have hmem_chk:∀ (vY vX:B0) (cls cpz:ℕ) (cws:L0 W),
         (cws.map W.tt).Nodup->(∀ w∈cws,WWF M xJ xL w)->
         (cws.map W.tt).toFinset=insert z xR->
         (vY=true->t'=0∨cws.length=k+3)->(vX=true->cws.length=k+2)->
         ⟨cls,xS,cpz,cws⟩∈vv m60 vY vX cls xS cpz cws:=by
       intro vY vX cls cpz cws hnc hwfc hfc hT hS
       unfold vv; cases vY
       · simp only [J,↓reduceIte]
         cases vX
         · simp
         · have hd:=vq hp hnc hwfc (hfc ▸ htl_tr) hle' (hS rfl)
           simp [hd,m60]
       · have h0:=yn hp hnc hwfc (hfc ▸ htl_tr) hle' (hT rfl)
         simp [h0,m60]
     have ha_mem:a_tt∈ws.map W.tt:=jq.mp (hs ▸ jx _ (by simp))
     obtain ⟨a,ha_in,rfl⟩:=jA.mp ha_mem
     have hz_props:=Y.mp hz
     have hzeq:z=M^^^a.tt:=N.mp hz_props.1
     have hws_le:ws.length<=k+3:=by
       rw [← jm W.tt,← jb hnd,hs]
       have:=jC ({a.tt}:F0 ℕ) xR; rw [jk] at this; omega
     have hfr:yQ M z ws=true:=
       zo hz_props.2.1 hz_props.2.2 (fun hm=>hout (jq.mpr hm))
     have hpor_u:zA ls a.tt z=true:=az ls a.tt z (by
       rcases hpor_c with h0 | hm | hlt
       · exact V h0
       · exact G (V (N.mp hm))
       · exact G (G hlt))
     obtain ⟨l0,xY,hws⟩:=List.append_of_mem ha_in
     let r:=l0++xY
     have hperm:ws.Perm (a::r):=by rw [hws]; exact List.perm_middle
     have hnd_ar:((a::r).map W.tt).Nodup:=(hperm.map W.tt).nodup_iff.mp hnd
     have ha_nr:a.tt∉r.map W.tt:=(jd.mp hnd_ar).1
     have hr_nd:(r.map W.tt).Nodup:=(jd.mp hnd_ar).2
     have hr_len:ws.length=r.length+1:=by simpa using hperm.length_eq
     have hwf_a:WWF M xJ xL a:=hwf a ha_in
     have hwf_r:∀ w∈r,WWF M xJ xL w:=fun w hw=>hwf w (hperm.mem_iff.mpr (by simp [hw]))
     let nw:W:=⟨z,m60^^^a.lo,m60^^^a.hi,a.hi&&&a.s1,a.s1,a.b,a.a,a.c⟩
     have hwf_nw:WWF M xJ xL nw:=by
       subst hzeq
       exact aw (fun pq h=>⟨(hp pq h).1,(hp pq h).2.2.1⟩) (fun p h=>(hL_ok p h).1) hwf_a
     have henne:∀ v,v∈r.map W.tt↔v∈xR∧v≠a.tt:=by
       intro v
       have hbase:(ws.map W.tt).toFinset=insert a.tt (r.map W.tt).toFinset:=by
         ext x; simp [(hperm.map W.tt).mem_iff]
       have he:v∈insert a.tt (r.map W.tt).toFinset↔v∈({a.tt}:F0 ℕ) ∪ xR:=by rw [← hbase,← hs]
       simp only [H,xj,N,jq] at he
       constructor
       · intro hv; have hne:v≠a.tt:=fun h=>ha_nr (h ▸ hv)
         rcases he.mp (G hv) with h1 | hr
         · exact absurd h1 hne
         · exact ⟨hr,hne⟩
       · rintro ⟨hv,hne⟩
         rcases he.mpr (G hv) with h1 | hr
         · exact absurd h1 hne
         · exact hr
     let keepA:B0:=decide (a.tt∈xR)
     have hli:=zi (nw:=nw) (fun p h=>(hL_ok p h).1) hwf_a hzeq rfl hz hperm yw hge32 keepA
     have hstep_inv:=hli.1
     have hpz0_lt:=hli.2.1
     have hz_nr:z∉r.map W.tt:=fun hm=>hzr (henne z |>.mp hm).1
     have hz_na:z≠a.tt:=fun he=>hout (hs ▸ by simp [he])
     let cws:=if keepA then nw::a::r else nw::r
     let cpz:=if keepA then (pz - a.c) - a.c else pz - a.c
     have hnd_c:(cws.map W.tt).Nodup:=by
       cases hka:keepA<;>simp only [cws,hka,↓reduceIte,J]
       · exact jd.mpr ⟨hz_nr,hr_nd⟩
       · exact jd.mpr ⟨by simp [nw,hz_na,hz_nr],jd.mpr ⟨ha_nr,hr_nd⟩⟩
     have hwfc:∀ w∈cws,WWF M xJ xL w:=by
       cases hka:keepA<;>simp only [cws,hka,↓reduceIte,J]
       · intro w hw; rcases je.mp hw with rfl | hw; exact hwf_nw; exact hwf_r w hw
       · intro w hw; rcases je.mp hw with rfl | hw; exact hwf_nw; rcases je.mp hw with rfl | hw; exact hwf_a; exact hwf_r w hw
     have hfc:(cws.map W.tt).toFinset=insert z xR:=by
       cases hka:keepA<;>simp only [cws,hka,↓reduceIte,J]
       · have ha':a.tt∉xR:=by simpa [keepA] using hka
         ext v; simp only [jw,jT,H,jq,henne,nw]
         constructor
         · rintro (rfl | ⟨hv,_⟩); exact V rfl; exact G hv
         · rintro (rfl | hv); exact V rfl; exact G ⟨hv,fun h=>ha' (h ▸ hv)⟩
       · have ha':a.tt∈xR:=by simpa [keepA] using hka
         ext v; simp only [jw,jT,H,jq,henne,nw]
         constructor
         · rintro (rfl | rfl | ⟨hv,_⟩); exact V rfl; exact G ha'; exact G hv
         · rintro (rfl | hv); exact V rfl
           by_cases h1:v=a.tt
           · exact G (V h1)
           · exact G (G ⟨hv,h1⟩)
     have hlen_c:cws.length<=k+3:=by
       rw [← jm W.tt,← jb hnd_c,hfc,O hzr]; omega
     have hcpz_gd:cpz&&&gd=gd:=va hL_ok hnd_c hwfc hstep_inv (hfc ▸ htl_tr) hle' ht'_le
     have hpz0_gd:(pz - a.c)&&&gd=gd:=by
       rw [yA xL.length (pz - a.c) hpz0_lt]
       intro l hl
       have h32c:=(yA xL.length cpz hstep_inv.1).mp hcpz_gd l hl
       cases hka:keepA<;>simp only [cpz,hka,↓reduceIte,J] at h32c
       · exact h32c
       · have hac_bl:=yr hwf_a
         have hsa:=xX xL.length (pz - a.c) a.c hpz0_lt hac_bl.1
           (fun j hj=>by rw [(hli.2.2 j hj).2]; have:=hge32 j hj; have:=(hac_bl.2 j hj).1; omega)
         rw [hsa.2 l hl] at h32c; omega
     have ay:yj true cws=m60:=yU hp hwfc (hfc ▸ htl_tr)
     have hbase_cut:I (I 0 (yj true l0)) (yj true xY)=yj true r:=by
       simp [r,zI]
     have hun:⟨z,xS,cpz,cws⟩∈vp xS M m60 gd (k+3) ws.length ls pz ws a (I 0 (yj true l0)) r xY:=by
       unfold vp
       have hpor':zA ls a.tt (jH M a.tt)=true:=by simpa [zE,← hzeq] using hpor_u
       have hpz0':F (U (js pz a.c) gd) gd=true:=jv.mpr hpz0_gd
       have hfr':yQ M (jH M a.tt) ws=true:=by simpa [zE,← hzeq] using hfr
       simp only [hpor',jt,J,↓reduceIte,hpz0',hfr',jU]
       have hnw_eq:(⟨jH M a.tt,jH m60 a.lo,jH m60 a.hi,U a.hi a.s1,a.s1,a.b,a.a,a.c⟩:W)=nw:=by
         simp [nw,hzeq]
       have hbase_eq:I (I (I 0 (yj true l0)) (yj true xY)) a.s1=yO true nw|||yj true r:=by
         rw [hbase_cut,ye,jn]; rfl
       rw [hnw_eq,hbase_eq,show jH M a.tt=z from hzeq.symm]
       cases hka:keepA<;>simp only [cws,cpz,hka,↓reduceIte,J] at hnd_c hwfc hfc hlen_c hcpz_gd ay ⊢
       · left
         have hle_b:jD ws.length (k+3)=true:=xc.mpr hws_le
         have hcut_b:F (yO true nw|||yj true r) m60=true:=by simpa [jv,yF] using ay
         simp only [hle_b,hcut_b,xn,↓reduceIte]
         exact hmem_chk (!xS||F ws.length (k+3)) (xS&&F (jc ws.length) (k+3)) z (pz - a.c) (nw::r) hnd_c hwfc hfc
           (fun h=>by
                        cases xS<;>simp only [xi,jt,Bool.false_or,Bool.true_or,vS,↓reduceIte,J] at h vo ht'_le ⊢
                        · left; omega
                        · right; have heq:=jv.mp h; simp; omega)
           (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
       · right
         have hle_b:jD (jc ws.length) (k+3)=true:=xc.mpr (by simp at hlen_c; omega)
         have hgd_b:F (U (js (js pz a.c) a.c) gd) gd=true:=jv.mpr hcpz_gd
         simp only [hle_b,hgd_b,xn,↓reduceIte]
         exact hmem_chk (!xS||F (jc ws.length) (k+3)) (xS&&F (jc (jc ws.length)) (k+3)) z ((pz - a.c) - a.c) (nw::a::r) hnd_c hwfc hfc
           (fun h=>by
                        cases xS<;>simp only [xi,jt,Bool.false_or,Bool.true_or,vS,↓reduceIte,J] at h vo ht'_le ⊢
                        · left; omega
                        · right; have heq:=jv.mp h; simp; omega)
           (fun h=>by have heq:=jv.mp (jI.mp h).2; simp; omega)
     have hmem_un:⟨z,xS,cpz,cws⟩∈zH xS M m60 gd (k+3) ws.length ls pz ws ws [] 0:=by
       have htmp:⟨z,xS,cpz,cws⟩∈zH xS M m60 gd (k+3) ws.length ls pz ws (l0++(a::xY)) [] 0:=by
         apply qw l0 [] 0 xY ⟨z,xS,cpz,cws⟩
         simpa [r] using hun
       rwa [← hws] at htmp
     unfold kidsL; simp only [qU,jt,J,↓reduceIte]
     have hne_cap:F ws.length (k+4)=false:=by
       cases hb:F ws.length (k+4)
       · rfl
       · have:=jv.mp hb; omega
     simp only [hne_cap,J,↓reduceIte]
     exact ⟨⟨z,xS,cpz,cws⟩,List.mem_append_right _ hmem_un,zs',t',hle',ht'_le,hnd_c,hwfc,hstep_inv,hfc ▸ htl_por_trim⟩
theorem qo {xS:B0} {M xK:ℕ} {yM:ℕ->F0 ℕ}
   {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   (ht0:xK≠0) (ht1:xK≠M)
   (hp:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
                       M.testBit pq.2=true∧xK.testBit pq.2=false)
   (hL_ok:∀ p∈xL,p.1&&&M=p.1∧xK&&&p.1≠0∧xK&&&p.1≠p.1∧
     1<=p.2∧¬ yi (yl p.1) (yR p.1) (xK&&&p.1) (p.2 - 1) (qn xS p.2) (yM p.1)):
   ∀ (k ls:ℕ) (nt:B0) (pz t:ℕ) (zs:L0 (B0 × ℕ)) (ws:L0 W),
     (ws.map W.tt).Nodup->(∀ w∈ws,WWF M xJ xL w)->
     yX xS yM xL k nt pz ws->
     yI (yl M) (yR M) xK ls zs t (ws.map W.tt).toFinset->
     zs.length<=k->t<=vS xS nt k->
     noptF xS M xK (M^^^xK) (2^xJ.length - 1) (xW xL.length) k ls nt pz ws=true:=by
 intro k; induction k with
 | zero=>
   intro ls nt pz t zs ws hnd _ _ zh hle _
   have hz0:zs=[]:=jX (by omega)
   subst hz0
   obtain ⟨x,rfl,hx⟩:=yS hnd zh
   simp [noptF,qm,hx]
 | succ k ih=>
   cases k with
   | zero=>
     intro ls nt pz t zs ws hnd _ _ zh hle vo
     have hnt0:nt=false->t=0:=fun h=>by simp [vS,h] at vo; omega
     exact vL hnd hnt0 (yp zh) hle
   | succ k=>
     cases k with
     | zero=>
       intro ls nt pz t zs ws hnd hwf _ zh hle vo
       have hnt0:nt=false->t=0:=fun h=>by simp [vS,h] at vo; omega
       exact zW hnd (fun w hw=>(hwf w hw).sub) ht0 ht1 hnt0 (yp zh) hle
     | succ k=>
       intro ls nt pz t zs ws hnd hwf yw zh hle vo
       change qL xS M xK (2^xJ.length - 1) (xW xL.length) (k+2)
         (noptF xS M xK (M^^^xK) (2^xJ.length - 1) (xW xL.length) (k+2)) ls nt pz ws=true
       have hst:=qM xS M xK (2^xJ.length - 1) (xW xL.length) (k+2)
         (noptF xS M xK (M^^^xK) (2^xJ.length - 1) (xW xL.length) (k+2)) ⟨ls,nt,pz,ws⟩
       rw [hst,jE]
       by_cases hg:ws.map W.tt=[xK]
       · left; simp [qm,hg]
       · right; rw [jQ]
         obtain ⟨c,hc,zs',t',hle',ht'_le,hnc,hwfc,hinvc,hporc⟩:=
           qR hp hL_ok hnd hwf yw zh hle vo hg
         exact ⟨c,hc,ih c.ls c.nt c.pz t' zs' c.ws hnc hwfc hinvc hporc hle' ht'_le⟩
lemma zJ (tt:ℕ) (xL:L0 (ℕ × ℕ)):
   zF (vj tt xL) xL.length (fun l=>tt&&&(xL.getD l (0,0)).1=0):=by
 induction xL with
 | nil=>exact ⟨by simp [vj],fun l hl=>by simp at hl⟩
 | cons p xR ih=>
   unfold vj
   have hbit:(if F (U tt p.1) 0 then 1 else 0)<=1:=by split_ifs<;>decide
   refine ⟨?_,fun l hl=>?_⟩
   · simp only [ja,jM,jL]; have:=ih.1; omega
   · cases l with
     | zero=>
       rw [yv]; simp only [xt]
       have hm:((if F (U tt p.1) 0 then 1 else 0)+64*vj tt xR) % 64=
           (if F (U tt p.1) 0 then 1 else 0):=by omega
       rw [hm]; refine ⟨hbit,fun he=>?_⟩
       simpa [jv,yG] using he
     | succ l=>
       rw [yy]
       have hd:((if F (U tt p.1) 0 then 1 else 0)+64*vj tt xR) / 64=
           vj tt xR:=by omega
       rw [hd]; simpa [xr] using ih.2 l (jN hl)
lemma zK (tt:ℕ) (xL:L0 (ℕ × ℕ)):
   zF (vx tt xL) xL.length (fun l=>tt&&&(xL.getD l (0,0)).1=(xL.getD l (0,0)).1):=by
 induction xL with
 | nil=>exact ⟨by simp [vx],fun l hl=>by simp at hl⟩
 | cons p xR ih=>
   unfold vx
   have hbit:(if F (U tt p.1) p.1 then 1 else 0)<=1:=by split_ifs<;>decide
   refine ⟨?_,fun l hl=>?_⟩
   · simp only [ja,jM,jL]; have:=ih.1; omega
   · cases l with
     | zero=>
       rw [yv]; simp only [xt]
       have hm:((if F (U tt p.1) p.1 then 1 else 0)+64*vx tt xR) % 64=
           (if F (U tt p.1) p.1 then 1 else 0):=by omega
       rw [hm]; refine ⟨hbit,fun he=>?_⟩
       simpa [jv,yG] using he
     | succ l=>
       rw [yy]
       have hd:((if F (U tt p.1) p.1 then 1 else 0)+64*vx tt xR) / 64=
           vx tt xR:=by omega
       rw [hd]; simpa [xr] using ih.2 l (jN hl)
lemma qS {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)}
   {ws:L0 W} (hwf:∀ w∈ws,WWF M xJ xL w) (hlen:ws.length<=63):
   sumC ws < 64^xL.length∧
   ∀ l < xL.length,xO (sumC ws) l=xV ws l∧xV ws l<=ws.length:=by
 induction ws with
 | nil=>
   exact ⟨Nat.pos_of_ne_zero (by positivity),fun l _=>⟨by simp [sumC,xV,ve],by simp [xV]⟩⟩
 | cons w xR ih=>
   have hwf_w:=hwf w (by simp)
   have hwf_r:∀ x∈xR,WWF M xJ xL x:=fun x hx=>hwf x (jK _ hx)
   have ⟨hlt_r,hl_r⟩:=ih hwf_r (by simp only [ja] at hlen; omega)
   have hc_bl:=yr hwf_w
   have hadd:=vr xL.length w.c (sumC xR) hc_bl.1 hlt_r (fun l hl=>by
     have:=(hc_bl.2 l hl).1; have:=(hl_r l hl).1; have:=(hl_r l hl).2
     simp only [ja] at hlen; omega)
   refine ⟨hadd.1,fun l hl=>?_⟩
   change xO (w.c+sumC xR) l=xO w.c l+xV xR l∧
     xO w.c l+xV xR l<=xR.length+1
   rw [hadd.2 l hl,(hl_r l hl).1]
   have:=(hc_bl.2 l hl).1; have:=(hl_r l hl).2
   exact ⟨rfl,by omega⟩
lemma qP {M:ℕ} {xJ:L0 (ℕ × ℕ)} {xL:L0 (ℕ × ℕ)} {w:W}
   (h:qO M xJ xL w=true):WWF M xJ xL w:=by
 unfold qO at h
 simp only [xk,xh,jv,yG,ye,zE] at h
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨hsub,_⟩,_⟩,hlo⟩,hhi⟩,hs1⟩,hs0⟩,ha⟩,hb⟩,hc⟩:=h
 refine ⟨hsub,hlo,hhi,hs1,hs0,?_,?_,hc⟩
 · rw [ha]; exact zJ w.tt xL
 · rw [hb]; exact zK w.tt xL
def avMOf (yz:L0 ℕ) (M:ℕ):F0 ℕ:=
 (yz.map (·&&&M)).toFinset.filter (fun w=>w≠0∧w≠M)
theorem vA (xS:B0) {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   {M xK ngoal m60 xQ binit K:ℕ} {xL:L0 (ℕ × ℕ)} {inpw:L0 W}
   (hchk:checkNode NM xP xM yz M xK ngoal m60 xQ binit K xL inpw=true)
   (hL:∀ p∈xL,¬ yi (yl p.1) (yR p.1) (xM&&&p.1) (p.2 - 1) (qn xS p.2) (avMOf yz p.1))
   (hRoots:((inpw.sublists.filter (okRoot m60 xQ binit K)).map (fun l=>(⟨0,true,js binit (sumC l),l⟩:St))).all
     (fun s=>!noptF xS M xK ngoal m60 xQ K s.ls s.nt s.pz s.ws)=true):
   ¬ yi (yl M) (yR M) (xM&&&M) K (vS xS true K) (avMOf yz M):=by
 have testBit_CELL:∀ r:ℕ,xP.testBit r=decide (r < NM):=fun r=>by
   rw [hCELL,ji]
 unfold checkNode at hchk
 simp only [xk,xh,jv,xc,yG,zE,
   decide_eq_true_eq,xm,jE,List.contains_iff_mem,ak] at hchk
 obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hM_sub,ht_eq⟩,ht0_b⟩,ht1_b⟩,hngoal⟩,hm60⟩,hguard⟩,hbinit⟩,hK15⟩,hL_chk⟩,hnd_inpw⟩,hwf_inpw⟩,hcov_inpw⟩,hsub_inpw⟩:=hchk
 have ht0:xK≠0:=fun he=>by simp [he] at ht0_b
 have ht1:xK≠M:=fun he=>by simp [he] at ht1_b
 let xJ:=zf M xK (xH NM)
 have hpairs:∀ pq∈xJ,M.testBit pq.1=true∧xK.testBit pq.1=true∧
     M.testBit pq.2=true∧xK.testBit pq.2=false:=qB M xK (xH NM)
 have hL_props:∀ p∈xL,p.1&&&M=p.1∧xK&&&p.1≠0∧xK&&&p.1≠p.1∧
     1<=p.2∧¬ yi (yl p.1) (yR p.1) (xK&&&p.1) (p.2 - 1) (qn xS p.2) (avMOf yz p.1):=by
   intro p hp
   obtain ⟨⟨⟨⟨hp_sub,htp0⟩,htp1⟩,hp1⟩,_⟩:=hL_chk p hp
   have htp_eq:xK&&&p.1=xM&&&p.1:=by
     rw [ht_eq,jF,jr M p.1,hp_sub]
   refine ⟨hp_sub,?_,?_,hp1,?_⟩
   · rw [htp_eq]; intro he; simp [he] at htp0
   · rw [htp_eq]; intro he; simp [he] at htp1
   · rw [htp_eq]; exact hL p hp
 have hL_bnd:∀ p∈xL,1<=p.2∧p.2<=31:=by
   intro p hp; have hc:=hL_chk p hp; exact ⟨hc.1.2,hc.2⟩
 intro hb
 rw [← ht_eq] at hb
 obtain ⟨zs,hzs_le,S,hS_sub,zh⟩:=qq hb
 let l:=inpw.filter (fun w=>decide (w.tt∈S))
 have hl_sub:l∈inpw.sublists:=List.mem_sublists.mpr List.filter_sublist
 have hl_nd:(l.map W.tt).Nodup:=
   hnd_inpw.sublist (List.Sublist.map W.tt List.filter_sublist)
 have hwf_l:∀ w∈l,WWF M xJ xL w:=fun w hw=>
   qP (hwf_inpw w (xg.mp hw).1)
 have hl_fs:(l.map W.tt).toFinset=S:=by
   ext x; simp only [l,jq,jA,xg,decide_eq_true_eq]
   constructor
   · rintro ⟨w,⟨_,hwS⟩,rfl⟩; exact hwS
   · intro hxS
     have hx_av:=hS_sub hxS
     simp only [avMOf,Y,jq,jA] at hx_av
     rcases hx_av with ⟨⟨u,hu_in,rfl⟩,hx0,hx1⟩
     rcases hcov_inpw u hu_in with (h0 | h1) | hmem
     · exact absurd h0 hx0
     · exact absurd h1 hx1
     · obtain ⟨w,hw_in,hw_tt⟩:=jA.mp hmem
       exact ⟨w,⟨hw_in,hw_tt.symm ▸ hxS⟩,hw_tt⟩
 have hpor':yI (yl M) (yR M) xK 0 zs (vS xS true K) (l.map W.tt).toFinset:=hl_fs ▸ zh
 have htr':=yp hpor'
 have hcard_l:l.length<=K+1:=by
   have:=yc htr'
   rw [jb hl_nd,jm] at this; omega
 have hbi:=zv K xL hK15 hL_bnd
 have hsc:=qS hwf_l (by omega)
 have hsub_bi:=xX xL.length (yK K xL) (sumC l) hbi.1 hsc.1 (fun idx hidx=>by
   have hmem:xL.getD idx (0,0)∈xL:=by
     rw [jh,jJ hidx]; exact ju hidx
   have:=hL_bnd _ hmem
   rw [hbi.2 idx hidx,(hsc.2 idx hidx).1]; have:=(hsc.2 idx hidx).2; omega)
 have hinv_l:yX xS (avMOf yz) xL K true (binit - sumC l) l:=by
   rw [hbinit]
   refine ⟨hsub_bi.1,fun idx hidx=>?_⟩
   have hmem:xL.getD idx (0,0)∈xL:=by
     rw [jh,jJ hidx]; exact ju hidx
   have hlp:=hL_props _ hmem
   have hlb:=hL_bnd _ hmem
   rw [hsub_bi.2 idx hidx,hbi.2 idx hidx,(hsc.2 idx hidx).1]
   have hsl:=(hsc.2 idx hidx).2
   refine ⟨by omega,0,0,avMOf yz (xL.getD idx (0,0)).1,by cases xS<;>simp [vM],Finset.Subset.refl _,?_,by omega⟩
   intro w hw
   have hw_inpw:w∈inpw:=(xg.mp hw).1
   obtain ⟨u,hu_in,hu_eq⟩:=jA.mp (hsub_inpw w hw_inpw)
   have hwm:w.tt&&&(xL.getD idx (0,0)).1=u&&&(xL.getD idx (0,0)).1:=by
     rw [← hu_eq,jF,jr M _,hlp.1]
   rw [hwm]
   by_cases h0:u&&&(xL.getD idx (0,0)).1=0
   · exact V h0
   · by_cases h1:u&&&(xL.getD idx (0,0)).1=(xL.getD idx (0,0)).1
     · exact G (V h1)
     · exact G (G (Y.mpr ⟨jq.mpr (jA.mpr ⟨u,hu_in,rfl⟩),h0,h1⟩))
 have hgd_l:(binit - sumC l)&&&xQ=xQ:=by
   rw [hguard]; exact va hL_props hl_nd hwf_l hinv_l htr' hzs_le (le_refl _)
 have hne:l.isEmpty=false:=by
   cases hl:l
   · exfalso
     have h1:=yU hpairs hwf_l htr'
     rw [hl,vn] at h1
     have hp_pos:0 < xJ.length:=by
       have hpos:∃ b < NM,M.testBit b=true∧xK.testBit b=true:=by
         by_contra hall; push Not at hall
         apply ht0; apply X; intro b
         rw [Nat.zero_testBit]
         by_cases hb':b < NM
         · by_cases hMb:M.testBit b=true
           · exact xz.mpr (hall b hb' hMb)
           · have hm0:M.testBit b=false:=xz.mpr hMb
             rw [ht_eq,jy,hm0,xD]
         · have hMb:M.testBit b=false:=by
             have:=congrArg (fun n=>n.testBit b) hM_sub
             rw [jy,testBit_CELL] at this; simp [hb'] at this; exact this
           rw [ht_eq,jy,hMb,xD]
       have hneg:∃ b < NM,M.testBit b=true∧xK.testBit b=false:=by
         by_contra hall; push Not at hall
         apply ht1; apply X; intro b
         by_cases hb':b < NM
         · by_cases hMb:M.testBit b=true
           · have htb:xK.testBit b=true:=by
               cases h:xK.testBit b
               · exact absurd h (hall b hb' hMb)
               · rfl
             rw [htb,hMb]
           · have hm0:M.testBit b=false:=xz.mpr hMb
             rw [ht_eq,jy,hm0,xD]
         · have hMb:M.testBit b=false:=by
             have:=congrArg (fun n=>n.testBit b) hM_sub
             rw [jy,testBit_CELL] at this; simp [hb'] at this; exact this
           rw [ht_eq,jy,hMb,xD]
       obtain ⟨p,hp1,hp2,hp3⟩:=hpos
       obtain ⟨q,hq1,hq2,hq3⟩:=hneg
       have hmem:(p,q)∈xJ:=by
         simp only [xJ,zf,List.mem_flatMap,jA,xg,List.mem_range,
           xk,xh]
         exact ⟨p,⟨hp1,hp2,hp3⟩,q,⟨hq1,hq2,hq3⟩,rfl⟩
       exact List.length_pos_of_mem hmem
     have hpow:1 < 2^xJ.length:=Nat.one_lt_pow (Nat.ne_of_gt hp_pos) (by decide)
     omega
   · rfl
 have hok:okRoot m60 xQ binit K l=true:=by
   unfold okRoot
   simp only [hne,xi,Bool.true_and,xk,xc,jv,yG]
   refine ⟨⟨⟨hcard_l,hgd_l⟩,?_⟩,?_⟩
   · rw [hm60]
     cases hlen:F l.length (K+1)
     · simp only [xi]; exact yU hpairs hwf_l htr'
     · simp only [jt]; exact yn hpairs hl_nd hwf_l htr' hzs_le (G (jv.mp hlen))
   · split_ifs with h
     · rw [hm60]; exact vq hpairs hl_nd hwf_l htr' hzs_le h
     · rfl
 have hl_root:l∈inpw.sublists.filter (okRoot m60 xQ binit K):=xg.mpr ⟨hl_sub,hok⟩
 have h1:=qo ht0 ht1 hpairs hL_props K 0 true (binit - sumC l) (vS xS true K) zs l hl_nd hwf_l hinv_l hpor' hzs_le (le_refl _)
 rw [← hngoal,← hm60,← hguard] at h1
 have h2:=xm.mp hRoots ⟨0,true,js binit (sumC l),l⟩ (jA.mpr ⟨l,hl_root,rfl⟩)
 change !noptF xS M xK ngoal m60 xQ K 0 true (binit - sumC l) l=true at h2
 rw [h1] at h2; exact Bool.noConfusion h2
theorem prove_submat {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   {M xK ngoal m60 xQ binit K:ℕ} {xL:L0 (ℕ × ℕ)} {inpw:L0 W}
   (hchk:checkNode NM xP xM yz M xK ngoal m60 xQ binit K xL inpw=true)
   (hL:∀ p∈xL,SubRefute xM (avMOf yz) p.1 (p.2 - 1))
   (hRoots:((inpw.sublists.filter (okRoot m60 xQ binit K)).map (fun l=>(⟨0,true,js binit (sumC l),l⟩:St))).all
     (fun s=>!noptF true M xK ngoal m60 xQ K s.ls s.nt s.pz s.ws)=true):
   SubRefute xM (avMOf yz) M K:=
 vA true hCELL hchk hL hRoots
theorem prove_submat1 {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   {M xK ngoal m60 xQ binit K:ℕ} {xL:L0 (ℕ × ℕ)} {inpw:L0 W}
   (hchk:checkNode NM xP xM yz M xK ngoal m60 xQ binit K xL inpw=true)
   (hL:∀ p∈xL,SubRefute1 xM (avMOf yz) p.1 (p.2 - 1))
   (hRoots:((inpw.sublists.filter (okRoot m60 xQ binit K)).map (fun l=>(⟨0,true,js binit (sumC l),l⟩:St))).all
     (fun s=>!noptF false M xK ngoal m60 xQ K s.ls s.nt s.pz s.ws)=true):
   SubRefute1 xM (avMOf yz) M K:=
 vA false hCELL hchk hL hRoots
theorem empty_submat {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   (M t n q g b k:ℕ) (L:L0 (ℕ × ℕ)) (ws:L0 W)
   (hc:checkNode NM xP xM yz M t n q g b k L ws=true)
   (hl:∀ v∈L,SubRefute xM (avMOf yz) v.1 (v.2 - 1))
   (he:(ws.sublists.filter (okRoot q g b k)).isEmpty=true):
   SubRefute xM (avMOf yz) M k:=by
 apply prove_submat hCELL hc hl
 cases eq:ws.sublists.filter (okRoot q g b k) with
 | nil=>rfl
 | cons _ _=>simp [eq] at he
theorem empty_submat1 {NM xP xM:ℕ} {yz:L0 ℕ}
   (hCELL:xP=2^NM - 1)
   (M t n q g b k:ℕ) (L:L0 (ℕ × ℕ)) (ws:L0 W)
   (hc:checkNode NM xP xM yz M t n q g b k L ws=true)
   (hl:∀ v∈L,SubRefute1 xM (avMOf yz) v.1 (v.2 - 1))
   (he:(ws.sublists.filter (okRoot q g b k)).isEmpty=true):
   SubRefute1 xM (avMOf yz) M k:=by
 apply prove_submat1 hCELL hc hl
 cases eq:ws.sublists.filter (okRoot q g b k) with
 | nil=>rfl
 | cons _ _=>simp [eq] at he
end LaneSoundness
section CircBridge
def qe:GateOp->B0
 | .not=>true
 | _=>false
def notCountG (gs:L0 Gate):ℕ:=
 (gs.filter fun g=>qe g.op).length
lemma ar:notCountG []=0:=rfl
lemma qp (g:Gate) (gs:L0 Gate):
   notCountG (g::gs)=(qe g.op).toNat+notCountG gs:=by
 rcases g with ⟨op,ins⟩
 unfold notCountG
 cases op<;>simp [qe]
 omega
lemma notCountG_eq_notCount (C:Circuit):
   notCountG C.gates=PEqualNP.NotBracket.notCount C:=by
 unfold notCountG PEqualNP.NotBracket.notCount
 congr 1
 apply List.filter_congr
 intro g _
 cases g.op<;>rfl
lemma zl (gs:L0 Gate):notCountG gs<=gs.length:=
 List.length_filter_le _ gs
def step (w:L0 B0) (g:Gate):L0 B0:=
 w++[g.op.eval (g.inputs.map fun i=>w.getD i false)]
def beh (W:L0 (L0 B0)) (i:ℕ):ℕ:=enc (W.map fun w=>w.getD i false)
theorem qG (W:L0 (L0 B0)) (i r:ℕ):
   (W.map fun w=>w.getD i false).getD r false=(W.getD r []).getD i false:=by
 simp only [jh,List.getElem?_map]; cases W[r]?<;>simp
theorem yu (W:L0 (L0 B0)) (i r:ℕ):
   (beh W i).testBit r=(W.getD r []).getD i false:=by
 rw [beh,zq,qG]
theorem zY {W:L0 (L0 B0)} {r:ℕ} (h:r < W.length):W.getD r []∈W:=by
 simp only [jh,jJ h,Option.getD_some]
 exact ju h
theorem zX {W:L0 (L0 B0)} {r:ℕ} (h:W.length<=r):W.getD r []=[]:=by
 simp [jh,List.getElem?_eq_none h]
theorem qI {w:L0 B0} {g:Gate} {i:ℕ} (hi:i≠w.length):
   (step w g).getD i false=w.getD i false:=by
 simp only [step,jh]
 rcases Nat.lt_or_gt_of_ne hi with h | h
 · rw [List.getElem?_append_left h]
 · rw [List.getElem?_eq_none (by simp; omega),List.getElem?_eq_none (by omega)]
theorem qH {w:L0 B0} {g:Gate}:
   (step w g).getD w.length false=g.op.eval (g.inputs.map fun i=>w.getD i false):=by
 simp [step,jh]
theorem qy (W:L0 (L0 B0)) (g:Gate) (r:ℕ):
   (W.map (fun w=>step w g)).getD r []=if r < W.length then step (W.getD r []) g else []:=by
 simp only [jh,List.getElem?_map]
 by_cases h:r < W.length
 · simp [h]
 · simp [h]
theorem qE {W:L0 (L0 B0)} {L:ℕ} (hl:∀ w∈W,w.length=L) (g:Gate) {i:ℕ}
   (hi:i≠L):beh (W.map (fun w=>step w g)) i=beh W i:=by
 apply X; intro r
 rw [yu,yu,qy]
 by_cases h:r < W.length
 · simp only [h,↓reduceIte]; rw [qI (by rw [hl _ (zY h)]; exact hi)]
 · simp only [h,↓reduceIte]; rw [zX (xx h)]
theorem beh_beyond {W:L0 (L0 B0)} {L:ℕ} (hl:∀ w∈W,w.length=L) {i:ℕ}
   (hi:L<=i):beh W i=0:=by
 apply X; intro r
 rw [yu,Nat.zero_testBit]
 by_cases h:r < W.length
 · exact List.getD_eq_default _ _ (by rw [hl _ (zY h)]; exact hi)
 · rw [zX (xx h)]; rfl
theorem ac {NM:ℕ} {W:L0 (L0 B0)} (hN:W.length=NM) (i r:ℕ) (hr:NM<=r):
   (beh W i).testBit r=false:=by
 rw [yu,zX (by omega)]; rfl
lemma qC {NM xP:ℕ} (hCELL:xP=2^NM - 1)
   {x:ℕ} (hx:∀ r,NM<=r->x.testBit r=false):x&&&xP=x:=by
 apply X; intro r
 rw [jy,hCELL,ji]
 by_cases h:r < NM<;>simp [h]; exact hx r (xx h)
lemma qK {NM xP:ℕ} (hCELL:xP=2^NM - 1)
   {x:ℕ} (hx:∀ r,NM<=r->x.testBit r=false):x|||xP=xP:=by
 apply X; intro r
 rw [jz,hCELL,ji]
 by_cases h:r < NM<;>simp [h]; exact hx r (xx h)
def okGateN (g:Gate):Prop:=
 g.op∈({GateOp.and,GateOp.or,GateOp.not}:Set GateOp)∧g.inputs.length<=2
theorem vk {NM:ℕ} {W:L0 (L0 B0)} {L:ℕ} (hl:∀ w∈W,w.length=L)
   (hN:W.length=NM) (g:Gate) (z:ℕ)
   (hz:∀ r,(r < NM->z.testBit r=
       g.op.eval (g.inputs.map fun i=>(W.getD r []).getD i false))∧
     (NM<=r->z.testBit r=false)):
   beh (W.map (fun w=>step w g)) L=z:=by
 apply X; intro r
 rw [yu,qy]
 by_cases h:r < W.length
 · simp only [h,↓reduceIte]
   have:=qH (w:=W.getD r []) (g:=g)
   rw [hl _ (zY h)] at this
   rw [this,(hz r).1 (hN ▸ h)]
 · simp only [h,↓reduceIte]; rw [(hz r).2 (by omega)]; rfl
theorem qQ {NM xP:ℕ} (hCELL:xP=2^NM - 1)
   {W:L0 (L0 B0)} {L:ℕ} (hl:∀ w∈W,w.length=L)
   (hN:W.length=NM) (av:F0 ℕ) (yw:∀ i,inAvailM xP av (beh W i))
   (g:Gate) (hg:okGateN g):
   ∃ z,(inAvailM xP av z∨(∃ a∈av,∃ b∈av,a≠b∧z∈yl xP a b)∨
       (g.op=GateOp.not∧∃ a∈av,z∈yR xP a))∧
     beh (W.map (fun w=>step w g)) L=z:=by
 obtain ⟨op,inputs⟩:=g
 obtain ⟨hop,hlen⟩:=hg
 simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hop
 simp only at hlen
 have hi:=ac hN
 have hmk:∀ r,NM<=r->xP.testBit r=false:=fun r hr=>by
   rw [hCELL,ji]; simp; omega
 have hmk':∀ r,r < NM->xP.testBit r=true:=fun r hr=>by
   rw [hCELL,ji]; simp; omega
 match inputs,hlen with
 | [],_=>
   rcases hop with rfl | rfl | rfl
   · refine ⟨xP,V (G (V rfl)),vk hl hN _ _ ?_⟩
     intro r; exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
   · refine ⟨0,V (V rfl),vk hl hN _ _ ?_⟩
     intro r; exact ⟨fun _=>by simp [GateOp.eval],fun _=>by simp⟩
   · refine ⟨xP,V (G (V rfl)),vk hl hN _ _ ?_⟩
     intro r; exact ⟨fun hr=>by simp [hmk' r hr,GateOp.eval],hmk r⟩
 | [i],_=>
   rcases hop with rfl | rfl | rfl
   · refine ⟨beh W i,V (yw i),vk hl hN _ _ ?_⟩
     intro r; exact ⟨fun _=>by simp [yu,GateOp.eval],hi i r⟩
   · refine ⟨beh W i,V (yw i),vk hl hN _ _ ?_⟩
     intro r; exact ⟨fun _=>by simp [yu,GateOp.eval],hi i r⟩
   · refine ⟨xP^^^beh W i,?_,vk hl hN _ _ ?_⟩
     · rcases yw i with h0 | h1 | hmem
       · left; right; left; simp [h0]
       · left; left; simp [h1]
       · by_cases hz0:xP^^^beh W i=0
         · exact V (V hz0)
         · by_cases hz1:xP^^^beh W i=xP
           · exact V (G (V hz1))
           · exact G (G ⟨rfl,beh W i,hmem,Y.mpr ⟨jO _,hz0,hz1⟩⟩)
     · intro r; exact ⟨fun hr=>by simp [jf,hmk' r hr,yu,GateOp.eval],
         fun hr=>by simp [jf,hmk r hr,hi i r hr]⟩
 | [i,j],_=>
   rcases hop with rfl | rfl | rfl
   · refine ⟨beh W i&&&beh W j,?_,vk hl hN _ _ ?_⟩
     · by_cases hz0:beh W i&&&beh W j=0
       · exact V (V hz0)
       · by_cases hz1:beh W i&&&beh W j=xP
         · exact V (G (V hz1))
         · rcases yw i with hi0 | hi1 | him
           · simp [hi0] at hz0
           · left; rw [hi1,jr,qC hCELL (hi j)]; exact yw j
           · rcases yw j with hj0 | hj1 | hjm
             · simp [hj0] at hz0
             · left; rw [hj1,qC hCELL (hi i)]; exact yw i
             · by_cases he:beh W i=beh W j
               · left; rw [he,jB]; exact yw j
               · exact G (V ⟨_,him,_,hjm,he,Y.mpr ⟨by simp,hz0,hz1⟩⟩)
     · intro r; exact ⟨fun _=>by simp [yu,GateOp.eval],fun hr=>by simp [hi i r hr]⟩
   · refine ⟨beh W i|||beh W j,?_,vk hl hN _ _ ?_⟩
     · by_cases hz0:beh W i|||beh W j=0
       · exact V (V hz0)
       · by_cases hz1:beh W i|||beh W j=xP
         · exact V (G (V hz1))
         · rcases yw i with hi0 | hi1 | him
           · left; rw [hi0,xF]; exact yw j
           · rw [hi1,jn,qK hCELL (hi j)] at hz1; exact absurd rfl hz1
           · rcases yw j with hj0 | hj1 | hjm
             · left; rw [hj0,xp]; exact yw i
             · rw [hj1,qK hCELL (hi i)] at hz1; exact absurd rfl hz1
             · by_cases he:beh W i=beh W j
               · left; rw [he,Nat.or_self]; exact yw j
               · exact G (V ⟨_,him,_,hjm,he,Y.mpr ⟨by simp,hz0,hz1⟩⟩)
     · intro r; exact ⟨fun _=>by simp [yu,GateOp.eval],fun hr=>by simp [hi i r hr,hi j r hr]⟩
   · refine ⟨xP^^^beh W i,?_,vk hl hN _ _ ?_⟩
     · rcases yw i with h0 | h1 | hmem
       · left; right; left; simp [h0]
       · left; left; simp [h1]
       · by_cases hz0:xP^^^beh W i=0
         · exact V (V hz0)
         · by_cases hz1:xP^^^beh W i=xP
           · exact V (G (V hz1))
           · exact G (G ⟨rfl,beh W i,hmem,Y.mpr ⟨jO _,hz0,hz1⟩⟩)
     · intro r; exact ⟨fun hr=>by simp [jf,hmk' r hr,yu,GateOp.eval],
         fun hr=>by simp [jf,hmk r hr,hi i r hr]⟩
 | _::_::_::_,h=>simp at h
def stepAll (gs:L0 Gate) (W:L0 (L0 B0)):L0 (L0 B0):=
 gs.foldl (fun W g=>W.map (fun w=>step w g)) W
theorem stepAll_eq (gs:L0 Gate):
   ∀ W,stepAll gs W=W.map (fun w=>gs.foldl step w):=by
 induction gs with
 | nil=>intro W; simp [stepAll]
 | cons g gs ih=>intro W; show stepAll gs (W.map (fun w=>step w g))=_; rw [ih,List.map_map]; rfl
theorem to_buildM1 {NM xP xM:ℕ} (hCELL:xP=2^NM - 1)
   (gs:L0 Gate) (hg:∀ g∈gs,okGateN g)
   (ht0:xM≠0) (ht1:xM≠xP):
   ∀ (L:ℕ) (W:L0 (L0 B0)) (av:F0 ℕ),(∀ w∈W,w.length=L)->W.length=NM->
     (∀ i,inAvailM xP av (beh W i))->∀ o,beh (stepAll gs W) o=xM->
     yi (yl xP) (yR xP) xM gs.length (notCountG gs) av:=by
 induction gs with
 | nil=>
   intro L W av _ _ yw o ho
   rcases (ho ▸ yw o) with h0 | h1 | hmem
   · exact absurd h0 ht0
   · exact absurd h1 ht1
   · exact hmem
 | cons g gs ih=>
   intro L W av hl hN yw o ho
   obtain ⟨z,hz,hbz⟩:=qQ hCELL hl hN av yw g (hg g (by simp))
   have hl':∀ w∈W.map (fun w=>step w g),w.length=L+1:=by
     intro w hw; obtain ⟨w0,hw0,rfl⟩:=jA.mp hw; simp [step,hl w0 hw0]
   have hN':(W.map (fun w=>step w g)).length=NM:=by simp [hN]
   rw [ja,qp]
   rcases hz with hin | ⟨a,ha,b,hb,hab,hz⟩ | ⟨hnot,a,ha,hz⟩
   · have hinv':∀ i,inAvailM xP av (beh (W.map (fun w=>step w g)) i):=by
       intro i; by_cases hi:i=L
       · subst hi; rw [hbz]; exact hin
       · rw [qE hl g hi]; exact yw i
     exact V (buildT_mono_t (ih (fun g hg'=>hg g (jK _ hg')) (L+1) _ av hl' hN' hinv' o ho) (Nat.le_add_left _ _))
   · have hinv':∀ i,inAvailM xP (insert z av) (beh (W.map (fun w=>step w g)) i):=by
       intro i; by_cases hi:i=L
       · subst hi; rw [hbz]; exact G (G (jl _ _))
       · rw [qE hl g hi]
         rcases yw i with h0 | h1 | hm
         · exact V h0
         · exact G (V h1)
         · exact G (G (jp hm))
     exact G (V ⟨a,ha,b,hb,hab,z,hz,
       buildT_mono_t (ih (fun g hg'=>hg g (jK _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho) (Nat.le_add_left _ _)⟩)
   · have hinv':∀ i,inAvailM xP (insert z av) (beh (W.map (fun w=>step w g)) i):=by
       intro i; by_cases hi:i=L
       · subst hi; rw [hbz]; exact G (G (jl _ _))
       · rw [qE hl g hi]
         rcases yw i with h0 | h1 | hm
         · exact V h0
         · exact G (V h1)
         · exact G (G (jp hm))
     simp only [hnot,qe,Bool.toNat_true]
     exact G (G ⟨by omega,a,ha,z,hz,
       by simpa only [Nat.add_sub_cancel_left] using ih (fun g hg'=>hg g (jK _ hg')) (L+1) _ (insert z av) hl' hN' hinv' o ho⟩)
theorem to_buildM {NM xP xM:ℕ} (hCELL:xP=2^NM - 1)
   (gs:L0 Gate) (hg:∀ g∈gs,okGateN g)
   (ht0:xM≠0) (ht1:xM≠xP):
   ∀ (L:ℕ) (W:L0 (L0 B0)) (av:F0 ℕ),(∀ w∈W,w.length=L)->W.length=NM->
     (∀ i,inAvailM xP av (beh W i))->∀ o,beh (stepAll gs W) o=xM->
     yi (yl xP) (yR xP) xM gs.length gs.length av:=
 fun L W av hl hN yw o ho=>
   buildT_mono_t (to_buildM1 hCELL gs hg ht0 ht1 L W av hl hN yw o ho) (zl gs)
end CircBridge
def NM : ℕ := 36
def CELL_FULL : ℕ := 68719476735
def TARGET_FULL : ℕ := 6075089166
def INP_ALL : List ℕ := [63,4032,258048,16515072,1056964608,67645734912,1090785345,2181570690,4363141380,8726282760,17452565520,34905131040]
def allCells : List (Fin 6 × Fin 6) := [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),(1,0),(1,1),(1,2),(1,3),(1,4),(1,5),(2,0),(2,1),(2,2),(2,3),(2,4),(2,5),(3,0),(3,1),(3,2),(3,3),(3,4),(3,5),(4,0),(4,1),(4,2),(4,3),(4,4),(4,5),(5,0),(5,1),(5,2),(5,3),(5,4),(5,5)]
def X_FULL : List (List Bool) := allCells.map (fun p => PEqualNP.Represents.oneEach p.1 p.2)
lemma hCELL : CELL_FULL = 2 ^ NM - 1 := by decide +kernel
lemma hX_len : X_FULL.length = NM := by decide +kernel
lemma hX_wlen : ∀ w ∈ X_FULL, w.length = 12 := by decide +kernel
lemma hTARGET_proper : TARGET_FULL ≠ 0 ∧ TARGET_FULL ≠ CELL_FULL ∧ TARGET_FULL &&& CELL_FULL = TARGET_FULL := by decide +kernel
lemma hINP_cov : (List.range 12).all (fun i => let x := beh X_FULL i; Nat.beq x 0 || Nat.beq x CELL_FULL || (INP_ALL.map (fun u => Nat.land u CELL_FULL)).contains x) = true := by decide +kernel
lemma hGOAL_eq : enc (allCells.map (fun p => (6075089166 : ℕ).testBit (6 * p.1.val + p.2.val))) = TARGET_FULL := by decide +kernel
abbrev SubR := SubRefute TARGET_FULL (avMOf INP_ALL)
abbrev mkIw := mkInpw NM INP_ALL
abbrev chkN := checkNode NM CELL_FULL TARGET_FULL INP_ALL
abbrev pSub := @prove_submat NM CELL_FULL TARGET_FULL INP_ALL hCELL
abbrev eSub := @empty_submat NM CELL_FULL TARGET_FULL INP_ALL hCELL
abbrev fnN (u : Bool) (M t ng m60 g k : ℕ) (s : St) : Bool := !noptF u M t ng m60 g k s.ls s.nt s.pz s.ws
abbrev rsN (m60 g bi k : ℕ) (iw : List W) : List St := (iw.sublists.filter (okRoot m60 g bi k)).map (fun l => ⟨0, true, Nat.sub bi (sumC l), l⟩)
section Checks
def rootSelection (bits : ℕ) : List W → List W
 | [] => []
 | w :: ws => bif bits.testBit 0 then w :: rootSelection (bits / 2) ws
     else rootSelection (bits / 2) ws
def cachedRoots (ws : List W) (budget : ℕ) (masks : List ℕ) : List St :=
 masks.map fun m => let wires := rootSelection m ws; ⟨0, true, budget - sumC wires, wires⟩
theorem rootChecked {l r : List St} {f : St → Bool} (h : l = r)
 (q : l.all f = true) : r.all f = true := h ▸ q
abbrev Q (l : List St) (f : St → Bool) := l.all f = true
abbrev T (l : List St) (n : ℕ) := l.take n
abbrev D (l : List St) (n : ℕ) := l.drop n
abbrev S (l : List St) (o n : ℕ) := T (D l o) n
abbrev E (l : List St) (u : Bool) (m x g k : ℕ) := l.flatMap (kidsL u m x g k)
theorem qa {l : List St} {f : St → Bool} (n : ℕ) (a : Q (T l n) f) (b : Q (D l n) f) : Q l f := all_first l f n a b
theorem qb {l : List St} {f : St → Bool} (o n : ℕ) (a : Q (S l o n) f) (b : Q (D l (o + n)) f) : Q (D l o) f := all_next l f o n a b
def pn_0 : ℕ := (Nat.lor (Nat.shiftLeft 0x3003003 60) 0x3003003003003)
def pn_1 : ℕ := (Nat.lor (Nat.shiftLeft 0x3003003 60) 0x3003003ffcffc)
def pn_2 : ℕ := (Nat.lor (Nat.shiftLeft 0x3c03c03c 60) 0x3c03c03c03c03c)
def pn_3 : ℕ := (Nat.lor (Nat.shiftLeft 0xc00c00c0 60) 0xc00c00c00c00c0)
def pn_4 : ℕ := (Nat.lor (Nat.shiftLeft 0xc00c00c0 60) 0xc0f3ff3f0c00c0)
def pn_5 : ℕ := (Nat.lor (Nat.shiftLeft 0x700700700 60) 0x700700700700700)
def pn_6 : ℕ := (Nat.lor (Nat.shiftLeft 0x700700700 60) 0x8ff700700700700)
def pn_7 : ℕ := (Nat.lor (Nat.shiftLeft 0xfffffffff 60) 0x0)
def pn_8 : ℕ := (Nat.lor (Nat.shiftLeft 0x800800800 60) 0x800800800800800)
def pn_9 : ℕ := (Nat.lor (Nat.shiftLeft 0x7ff7ff7ff 60) 0x0)
def pn_10 : ℕ := (Nat.lor (Nat.shiftLeft 0x7ff7ff7ff 60) 0x800800800800800)
def pn_11 : ℕ := (Nat.lor (Nat.shiftLeft 0x945945945 60) 0x945945945945945)
def pn_12 : ℕ := (Nat.lor (Nat.shiftLeft 0xfff 60) 0xfff000000000fff)
def pn_13 : ℕ := (Nat.lor (Nat.shiftLeft 0x88088088 60) 0x88088088088088)
def pn_14 : ℕ := (Nat.lor (Nat.shiftLeft 0xf77 60) 0xf77000000000f77)
def pn_15 : ℕ := (Nat.lor (Nat.shiftLeft 0x88088f77 60) 0xf77088088088f77)
def pn_16 : ℕ := (Nat.lor (Nat.shiftLeft 0xfff000 60) 0xffffff000)
def pn_17 : ℕ := (Nat.lor (Nat.shiftLeft 0x210210210 60) 0x210210210210210)
def pn_18 : ℕ := (Nat.lor (Nat.shiftLeft 0xdef000 60) 0xdefdef000)
def pn_19 : ℕ := (Nat.lor (Nat.shiftLeft 0x210def210 60) 0x210210defdef210)
def pn_20 : ℕ := (Nat.lor (Nat.shiftLeft 0xfff000000 60) 0xfff000000000)
def pn_21 : ℕ := (Nat.lor (Nat.shiftLeft 0x422422422 60) 0x422422422422422)
def pn_22 : ℕ := (Nat.lor (Nat.shiftLeft 0xbdd000000 60) 0xbdd000000000)
def pn_23 : ℕ := (Nat.lor (Nat.shiftLeft 0xbdd422422 60) 0x422bdd422422422)
def pn_24 : ℕ := (Nat.lor (Nat.shiftLeft 0xc0300c03 60) 0xc0300c0300c03)
def pn_25 : ℕ := (Nat.lor (Nat.shiftLeft 0xc0300c03 60) 0xc0300ffcff3fc)
def pn_26 : ℕ := (Nat.lor (Nat.shiftLeft 0x701c0701c 60) 0x701c0701c0701c)
def pn_27 : ℕ := (Nat.lor (Nat.shiftLeft 0x701c0701c 60) 0x73e3f8c1c0701c)
def pn_28 : ℕ := (Nat.lor (Nat.shiftLeft 0xfffff 60) 0xffc000000000000)
def pn_29 : ℕ := (Nat.lor (Nat.shiftLeft 0x1806018060 60) 0x180601806018060)
def pn_30 : ℕ := (Nat.lor (Nat.shiftLeft 0xe7f9f 60) 0xe7c000000000000)
def pn_31 : ℕ := (Nat.lor (Nat.shiftLeft 0x18060e7f9f 60) 0xe7c601806018060)
def pn_32 : ℕ := (Nat.lor (Nat.shiftLeft 0xfffff00000 60) 0x0)
def pn_33 : ℕ := (Nat.lor (Nat.shiftLeft 0xe0380e0380 60) 0xe0380e0380e0380)
def pn_34 : ℕ := (Nat.lor (Nat.shiftLeft 0x1fc7f00000 60) 0x0)
def pn_35 : ℕ := (Nat.lor (Nat.shiftLeft 0x1fc7fe0380 60) 0xe0380e0380e0380)
def pn_36 : ℕ := (Nat.lor (Nat.shiftLeft 0x3ff00000 60) 0x0)
def pn_37 : ℕ := (Nat.lor (Nat.shiftLeft 0x942509425 60) 0x94250942509425)
def pn_38 : ℕ := (Nat.lor (Nat.shiftLeft 0x3da00000 60) 0x0)
def pn_39 : ℕ := (Nat.lor (Nat.shiftLeft 0x97da09425 60) 0x94250942509425)
def pn_40 : ℕ := (Nat.lor (Nat.shiftLeft 0x2008020080 60) 0x200802008020080)
def pn_41 : ℕ := (Nat.lor (Nat.shiftLeft 0x2008020080 60) 0xdfc80dfc802037f)
def pn_42 : ℕ := (Nat.lor (Nat.shiftLeft 0xffc0000000 60) 0x3ff00000ffc00)
def pn_43 : ℕ := (Nat.lor (Nat.shiftLeft 0x1004010040 60) 0x100401004010040)
def pn_44 : ℕ := (Nat.lor (Nat.shiftLeft 0xefc0000000 60) 0x3bf00000efc00)
def pn_45 : ℕ := (Nat.lor (Nat.shiftLeft 0xefc4010040 60) 0x103bf10040efc40)
def pn_46 : ℕ := (Nat.lor (Nat.shiftLeft 0x3ff 60) 0x3ff00000)
def pn_47 : ℕ := (Nat.lor (Nat.shiftLeft 0x4210842108 60) 0x421084210842108)
def pn_48 : ℕ := (Nat.lor (Nat.shiftLeft 0x2f7 60) 0x2f700000)
def pn_49 : ℕ := (Nat.lor (Nat.shiftLeft 0x42108422f7 60) 0x42108422f742108)
def pn_50 : ℕ := (Nat.lor (Nat.shiftLeft 0xffc00 60) 0x0)
def pn_51 : ℕ := (Nat.lor (Nat.shiftLeft 0x84a1284a12 60) 0x84a1284a1284a12)
def pn_52 : ℕ := (Nat.lor (Nat.shiftLeft 0x7b400 60) 0x0)
def pn_53 : ℕ := (Nat.lor (Nat.shiftLeft 0x84a127b612 60) 0x84a1284a1284a12)
def pn_54 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x700 60) 0x70007000700070) 60) 0x7000700070007)
def pn_55 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x700 60) 0x70007000700070) 60) 0x70007fff8fff8)
def pn_56 : ℕ := (Nat.lor (Nat.shiftLeft 0xf 60) 0xfffffff00000000)
def pn_57 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3800 60) 0x380038003800380) 60) 0x38003800380038)
def pn_58 : ℕ := (Nat.lor (Nat.shiftLeft 0xf 60) 0xfc7ffc700000000)
def pn_59 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3800 60) 0x38003800380038f) 60) 0xfc7ffc700380038)
def pn_60 : ℕ := (Nat.lor (Nat.shiftLeft 0xffff0 60) 0x0)
def pn_61 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3c003 60) 0xc003c003c003c00) 60) 0x3c003c003c003c0)
def pn_62 : ℕ := (Nat.lor (Nat.shiftLeft 0xfc3f0 60) 0x0)
def pn_63 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3c003 60) 0xc003c003c0fc3f0) 60) 0x3c003c003c003c0)
def pn_64 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff 60) 0xffffffffff00000) 60) 0x0)
def pn_65 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc000c 60) 0xc000c000c000) 60) 0xc000c000c000c00)
def pn_66 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf3 60) 0xfff3fff3ff00000) 60) 0x0)
def pn_67 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc00f3 60) 0xfff3fff3ff0c000) 60) 0xc000c000c000c00)
def pn_68 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff00 60) 0x0) 60) 0x0)
def pn_69 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf000f0 60) 0xf000f000f000f) 60) 0xf000f000f000)
def pn_70 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff00 60) 0x0) 60) 0x0)
def pn_71 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff0 60) 0xf000f000f000f) 60) 0xf000f000f000)
def pn_72 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x44904 60) 0x490449044904490) 60) 0x449044904490449)
def pn_73 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfbb600 60) 0x0) 60) 0x0)
def pn_74 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfbb604 60) 0x490449044904490) 60) 0x449044904490449)
def pn_75 : ℕ := (Nat.lor (Nat.shiftLeft 0xffffffff0 60) 0xffff)
def pn_76 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x101010 60) 0x101010101010101) 60) 0x10101010101010)
def pn_77 : ℕ := (Nat.lor (Nat.shiftLeft 0xefefefef0 60) 0xefef)
def pn_78 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x101010 60) 0x101010efefefef1) 60) 0x1010101010efef)
def pn_79 : ℕ := (Nat.lor (Nat.shiftLeft 0xffff000000000 60) 0xffffffff0000)
def pn_80 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x208020 60) 0x802080208020802) 60) 0x80208020802080)
def pn_81 : ℕ := (Nat.lor (Nat.shiftLeft 0xdf7f000000000 60) 0xdf7fdf7f0000)
def pn_82 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x208020 60) 0x80df7f208020802) 60) 0x80df7fdf7f2080)
def pn_83 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x492249 60) 0x224922492249224) 60) 0x922492249224922)
def pn_84 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xff 60) 0xff000000000000f) 60) 0xfff000000000000)
def pn_85 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x820482 60) 0x48204820482048) 60) 0x204820482048204)
def pn_86 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7d 60) 0xfb0000000000007) 60) 0xdfb000000000000)
def pn_87 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x82047d 60) 0xfb8204820482047) 60) 0xdfb820482048204)
def pn_88 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 60) 0x6000c0018003) 60) 0x6000c0018003)
def pn_89 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3 60) 0x6000c0018003) 60) 0x6000fffe7ffc)
def pn_90 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3c 60) 0x7800f001e003c) 60) 0x7800f001e003c)
def pn_91 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0 60) 0x180030006000c0) 60) 0x180030006000c0)
def pn_92 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xc0 60) 0x180030006000c0) 60) 0xfe7ffcfc06000c0)
def pn_93 : ℕ := (Nat.lor (Nat.shiftLeft 0x7fff 60) 0x0)
def pn_94 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x700 60) 0xe001c003800700) 60) 0xe001c003800700)
def pn_95 : ℕ := (Nat.lor (Nat.shiftLeft 0x78ff 60) 0x0)
def pn_96 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x700 60) 0xe001c0038078ff) 60) 0xe001c003800700)
def pn_97 : ℕ := (Nat.lor (Nat.shiftLeft 0xfffffffffff8000 60) 0x0)
def pn_98 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800 60) 0x100020004000800) 60) 0x100020004000800)
def pn_99 : ℕ := (Nat.lor (Nat.shiftLeft 0xefffdfffbff8000 60) 0x0)
def pn_100 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800 60) 0xefffdfffbff8800) 60) 0x100020004000800)
def pn_101 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fff 60) 0x0) 60) 0x0)
def pn_102 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7000 60) 0xe001c0038007000) 60) 0xe001c0038007000)
def pn_103 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff 60) 0x0) 60) 0x0)
def pn_104 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfff 60) 0xe001c0038007000) 60) 0xe001c0038007000)
def pn_105 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x945 60) 0x128a25144a28945) 60) 0x128a25144a28945)
def pn_106 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x76ba 60) 0x0) 60) 0x0)
def pn_107 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x76ba 60) 0x128a25144a28945) 60) 0x128a25144a28945)
def pn_108 : ℕ := (Nat.lor (Nat.shiftLeft 0x3fffffff 60) 0x7fff)
def pn_109 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1088 60) 0x211042208441088) 60) 0x211042208441088)
def pn_110 : ℕ := (Nat.lor (Nat.shiftLeft 0x37bbef77 60) 0x6f77)
def pn_111 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1088 60) 0x211042237bbef77) 60) 0x211042208446f77)
def pn_112 : ℕ := (Nat.lor (Nat.shiftLeft 0x1fffc0000000 60) 0x1fffffff8000)
def pn_113 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2210 60) 0x442088411082210) 60) 0x442088411082210)
def pn_114 : ℕ := (Nat.lor (Nat.shiftLeft 0x177bc0000000 60) 0x177beef78000)
def pn_115 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2210 60) 0x442177bd1082210) 60) 0x442177beef7a210)
def pn_116 : ℕ := (Nat.lor (Nat.shiftLeft 0xfffe00000000000 60) 0xfffe00000000000)
def pn_117 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4422 60) 0x8845108a2114422) 60) 0x8845108a2114422)
def pn_118 : ℕ := (Nat.lor (Nat.shiftLeft 0x77ba00000000000 60) 0x77ba00000000000)
def pn_119 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4422 60) 0x77bb108a2114422) 60) 0x77bb108a2114422)
def pn_120 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7 60) 0x70000700007) 60) 0x70000700007) 60) 0x70000700007)
def pn_121 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7 60) 0x70000700007) 60) 0x70000700007) 60) 0xffff8ffff8ffff8)
def pn_122 : ℕ := (Nat.lor (Nat.shiftLeft 0xfffff 60) 0x0)
def pn_123 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf8 60) 0xf8000f8000f8) 60) 0xf8000f8000f8) 60) 0xf8000f8000f8)
def pn_124 : ℕ := (Nat.lor (Nat.shiftLeft 0xfff07 60) 0x0)
def pn_125 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf8 60) 0xf8000f8000f8) 60) 0xf8000f8fff07) 60) 0xf8000f8000f8)
def pn_126 : ℕ := (Nat.lor (Nat.shiftLeft 0xffffffffff00000 60) 0x0)
def pn_127 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf00 60) 0xf0000f0000f00) 60) 0xf0000f0000f00) 60) 0xf0000f0000f00)
def pn_128 : ℕ := (Nat.lor (Nat.shiftLeft 0xff0ffff0ff00000 60) 0x0)
def pn_129 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf00 60) 0xf0000f0000f00) 60) 0xff0ffff0ff00f00) 60) 0xf0000f0000f00)
def pn_130 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffffffff 60) 0x0) 60) 0x0)
def pn_131 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf000 60) 0xf0000f0000f000) 60) 0xf0000f0000f000) 60) 0xf0000f0000f000)
def pn_132 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf0ffff0fff 60) 0x0) 60) 0x0)
def pn_133 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf000 60) 0xf000f0ffff0fff) 60) 0xf0000f0000f000) 60) 0xf0000f0000f000)
def pn_134 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffff 60) 0xfffff0000000000) 60) 0x0) 60) 0x0)
def pn_135 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf0000 60) 0xf0000f0000f0000) 60) 0xf0000f0000f0000) 60) 0xf0000f0000f0000)
def pn_136 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 60) 0xffff0000000000) 60) 0x0) 60) 0x0)
def pn_137 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffff 60) 0xfffff0000f0000) 60) 0xf0000f0000f0000) 60) 0xf0000f0000f0000)
def pn_138 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffff0000000000 60) 0x0) 60) 0x0)
def pn_139 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1109 60) 0x11090110901109) 60) 0x11090110901109) 60) 0x11090110901109)
def pn_140 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfeef60000000000 60) 0x0) 60) 0x0)
def pn_141 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1109 60) 0xfeef60110901109) 60) 0x11090110901109) 60) 0x11090110901109)
def pn_142 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffff 60) 0x0) 60) 0xfffff)
def pn_143 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10210 60) 0x102101021010210) 60) 0x102101021010210) 60) 0x102101021010210)
def pn_144 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xefdef 60) 0x0) 60) 0xefdef)
def pn_145 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10210 60) 0x1021010210efdef) 60) 0x102101021010210) 60) 0x1021010210efdef)
def pn_146 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffff 60) 0xfffff00000) 60) 0xfffff) 60) 0xfffff00000)
def pn_147 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x400 60) 0x4000040000400) 60) 0x4000040000400) 60) 0x4000040000400)
def pn_148 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffbff 60) 0xffbff00000) 60) 0xffbff) 60) 0xffbff00000)
def pn_149 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffbff 60) 0x400ffbff00400) 60) 0x40000400ffbff) 60) 0x400ffbff00400)
def pn_150 : ℕ := (Nat.lor (Nat.shiftLeft 0xfffff00000 60) 0xfffff0000000000)
def pn_151 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x22020 60) 0x220202202022020) 60) 0x220202202022020) 60) 0x220202202022020)
def pn_152 : ℕ := (Nat.lor (Nat.shiftLeft 0xddfdf00000 60) 0xddfdf0000000000)
def pn_153 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x22020 60) 0x220202202022020) 60) 0x22020ddfdf22020) 60) 0xddfdf2202022020)
def pn_154 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x44842 60) 0x448424484244842) 60) 0x448424484244842) 60) 0x448424484244842)
def pn_155 : ℕ := (Nat.lor (Nat.shiftLeft 0xfffff0000000000 60) 0x0)
def pn_156 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x88084 60) 0x880848808488084) 60) 0x880848808488084) 60) 0x880848808488084)
def pn_157 : ℕ := (Nat.lor (Nat.shiftLeft 0x77f7b0000000000 60) 0x0)
def pn_158 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x88084 60) 0x880848808488084) 60) 0x77f7b8808488084) 60) 0x880848808488084)
def pn_159 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c00 60) 0x3800070000e000) 60) 0x1c0003800070000) 60) 0xe0001c000380007)
def pn_160 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c00 60) 0x3800070000e000) 60) 0x1c0003800070000) 60) 0xffffe3fffc7fff8)
def pn_161 : ℕ := (Nat.lor (Nat.shiftLeft 0xffff 60) 0xe00000000000000)
def pn_162 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e000 60) 0x7c000f8001f0003) 60) 0xe0007c000f8001f) 60) 0x3e0007c000f8)
def pn_163 : ℕ := (Nat.lor (Nat.shiftLeft 0xffe0 60) 0xe00000000000000)
def pn_164 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3e000 60) 0x7c000f8001f0003) 60) 0xe0007c000f8ffe0) 60) 0xe003e0007c000f8)
def pn_165 : ℕ := (Nat.lor (Nat.shiftLeft 0x3fffffffff0000 60) 0x0)
def pn_166 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3c0007 60) 0x8000f0001e0003c) 60) 0x78000f0001e0) 60) 0x3c00078000f00)
def pn_167 : ℕ := (Nat.lor (Nat.shiftLeft 0x3f87fff0ff0000 60) 0x0)
def pn_168 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3c0007 60) 0x8000f0001e0003c) 60) 0x3f87fff0ff01e0) 60) 0x3c00078000f00)
def pn_169 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ffffffffffff 60) 0xfc0000000000000) 60) 0x0)
def pn_170 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c00038 60) 0x70000e0001c0) 60) 0x3800070000e00) 60) 0x1c000380007000)
def pn_171 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x78ffff1fffe3f 60) 0xfc0000000000000) 60) 0x0)
def pn_172 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1c00038 60) 0x78ffff1fffe3f) 60) 0xfc3800070000e00) 60) 0x1c000380007000)
def pn_173 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffffff 60) 0xff8000000000000) 60) 0x0) 60) 0x0)
def pn_174 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e0003c0 60) 0x78000f0001e00) 60) 0x3c00078000f000) 60) 0x1e0003c00078000)
def pn_175 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffc3f 60) 0xff8000000000000) 60) 0x0) 60) 0x0)
def pn_176 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fffc3f 60) 0xfff8000f0001e00) 60) 0x3c00078000f000) 60) 0x1e0003c00078000)
def pn_177 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ff 60) 0xff8000000000000) 60) 0x0) 60) 0x0)
def pn_178 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x442408 60) 0x848110902212044) 60) 0x240884811090221) 60) 0x204424088481109)
def pn_179 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f7 60) 0x7b0000000000000) 60) 0x0) 60) 0x0)
def pn_180 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4427f7 60) 0x7b0110902212044) 60) 0x240884811090221) 60) 0x204424088481109)
def pn_181 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fff 60) 0xfc00007ffff0000) 60) 0x7ffff)
def pn_182 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2004040 60) 0x80801010020200) 60) 0x404008080101002) 60) 0x20040400808010)
def pn_183 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1dff 60) 0xbc000077fef0000) 60) 0x77fef)
def pn_184 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x2004040 60) 0x80801010021dff) 60) 0xbc400877fef1002) 60) 0x20040400877fef)
def pn_185 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1ffffc00 60) 0x0) 60) 0x3ffff80000ffff) 60) 0xe00003ffff80000)
def pn_186 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x800010 60) 0x200004000080) 60) 0x1000020000400) 60) 0x8000100002000)
def pn_187 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f7ffc00 60) 0x0) 60) 0x3efff80000fbff) 60) 0xe00003efff80000)
def pn_188 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1f7ffc10 60) 0x200004000080) 60) 0x3efff82000fbff) 60) 0xe08003efff82000)
def pn_189 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xffffe000 60) 0x0) 60) 0x1ffffc000000000)
def pn_190 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4088081 60) 0x101022020440408) 60) 0x808110102202044) 60) 0x40880811010220)
def pn_191 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xdfbbe000 60) 0x0) 60) 0x1bf77c000000000)
def pn_192 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x4088081 60) 0x1010220dfbbe408) 60) 0x808110102202044) 60) 0x1bf77c811010220)
def pn_193 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x9110922 60) 0x212444248884911) 60) 0x92221244424888) 60) 0x491109222124442)
def pn_194 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ffff00000000 60) 0x0) 60) 0x0)
def pn_195 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10221204 60) 0x424088481109022) 60) 0x120442408848110) 60) 0x902212044240884)
def pn_196 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3f77b00000000 60) 0x0) 60) 0x0)
def pn_197 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x10221204 60) 0x423f77b81109022) 60) 0x120442408848110) 60) 0x902212044240884)
def pn_198 : ℕ := (Nat.lor (Nat.shiftLeft 0x1ff 60) 0xfffffffffffffff)
def pn_199 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x700000e000 60) 0x1c000038000070) 60) 0xe00001c0000) 60) 0x380000700000e00) 60) 0x1c00003800007)
def pn_200 : ℕ := (Nat.lor (Nat.shiftLeft 0x1ff 60) 0xffe3ffffc7ffff8)
def pn_201 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x700000e000 60) 0x1c000038000070) 60) 0xe00001c0000) 60) 0x380000700000fff) 60) 0xffe3ffffc7ffff8)
def pn_202 : ℕ := (Nat.lor (Nat.shiftLeft 0xfffffe00 60) 0x0)
def pn_203 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf80001f0000 60) 0x3e00007c0000f80) 60) 0x1f00003e00007) 60) 0xc0000f80001f000) 60) 0x3e00007c0000f8)
def pn_204 : ℕ := (Nat.lor (Nat.shiftLeft 0xfffe0e00 60) 0x0)
def pn_205 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf80001f0000 60) 0x3e00007c0000f80) 60) 0x1f00003e00007) 60) 0xc0000f8fffe0e00) 60) 0x3e00007c0000f8)
def pn_206 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ffff 60) 0xfffffff00000000) 60) 0x0)
def pn_207 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf00001e00003 60) 0xc0000780000f000) 60) 0x1e00003c000078) 60) 0xf00001e0000) 60) 0x3c0000780000f00)
def pn_208 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3ff87 60) 0xffff0ff00000000) 60) 0x0)
def pn_209 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf00001e00003 60) 0xc0000780000f000) 60) 0x1e00003c03ff87) 60) 0xffff0ff001e0000) 60) 0x3c0000780000f00)
def pn_210 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf 60) 0xffffffffffc0000) 60) 0x0) 60) 0x0)
def pn_211 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf00001e00003c 60) 0x780000f0000) 60) 0x1e00003c0000780) 60) 0xf00001e00003) 60) 0xc0000780000f000)
def pn_212 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf 60) 0xe1ffffc3ffc0000) 60) 0x0) 60) 0x0)
def pn_213 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xf00001e00003c 60) 0x780000f000f) 60) 0xe1ffffc3ffc0780) 60) 0xf00001e00003) 60) 0xc0000780000f000)
def pn_214 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fff 60) 0xffffffffffffff0) 60) 0x0) 60) 0x0) 60) 0x0)
def pn_215 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x700000e00001c0 60) 0x380000700000) 60) 0xe00001c00003800) 60) 0x700000e00001c) 60) 0x38000070000)
def pn_216 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1e3f 60) 0xfffc7ffff8ffff0) 60) 0x0) 60) 0x0) 60) 0x0)
def pn_217 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x700000e0001e3f 60) 0xfffc7ffff8ffff0) 60) 0xe00001c00003800) 60) 0x700000e00001c) 60) 0x38000070000)
def pn_218 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ffffffffffe000 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0)
def pn_219 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x780000f00001e00 60) 0x3c0000780000f) 60) 0x1e00003c000) 60) 0x780000f00001e0) 60) 0x3c0000780000)
def pn_220 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ffff0ffffe000 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0)
def pn_221 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7ffff0fffffe00 60) 0x3c0000780000f) 60) 0x1e00003c000) 60) 0x780000f00001e0) 60) 0x3c0000780000)
def pn_222 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfffffe000 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0)
def pn_223 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x11109022212044 60) 0x424088848111090) 60) 0x222120444240888) 60) 0x481110902221204) 60) 0x442408884811109)
def pn_224 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfdddec000 60) 0x0) 60) 0x0) 60) 0x0) 60) 0x0)
def pn_225 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x11109fdddec044 60) 0x424088848111090) 60) 0x222120444240888) 60) 0x481110902221204) 60) 0x442408884811109)
def pn_226 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffff0 60) 0x1fffffc0000) 60) 0x0) 60) 0x7fffff)
def pn_227 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80210100420200 60) 0x840401080802101) 60) 0x4202008404010) 60) 0x808021010042020) 60) 0x84040108080210)
def pn_228 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x77fdef0 60) 0x1dff7bc0000) 60) 0x0) 60) 0x77fdef)
def pn_229 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x80210100420200 60) 0x8404010877fdef1) 60) 0x421dff7bc4010) 60) 0x808021010042020) 60) 0x8404010877fdef)
def pn_230 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7fffff000000000 60) 0xf) 60) 0xffffe0000000000) 60) 0xfffffe00) 60) 0x3fffff800000)
def pn_231 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x20400040800081 60) 0x102000204000) 60) 0x408000810001020) 60) 0x2040004080008) 60) 0x100010200020400)
def pn_232 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7dfbff000000000 60) 0xf) 60) 0xbf7fe0000000000) 60) 0xfbf7fe00) 60) 0x3efdff800000)
def pn_233 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x7dfbff040800081 60) 0x10200020400f) 60) 0xbf7fe0810001020) 60) 0x20400fbf7fe08) 60) 0x1003efdff820400)
def pn_234 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x3fffff8000000 60) 0x0) 60) 0x7fffff000001ff) 60) 0xfffc00000000000)
def pn_235 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x102020204040408 60) 0x80810101020202) 60) 0x40404080808101) 60) 0x10202020404040) 60) 0x808081010102020)
def pn_236 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x37efef8000000 60) 0x0) 60) 0x6fdfdf000001bf) 60) 0x7f7c00000000000)
def pn_237 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x102020204040408 60) 0x837efef9020202) 60) 0x40404080808101) 60) 0x6fdfdf204041bf) 60) 0x7f7c81010102020)
def pn_238 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x244842489084912 60) 0x109224212448424) 60) 0x890849121092242) 60) 0x124484248908491) 60) 0x210922421244842)
def pn_239 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x1fff 60) 0xffc000000000000) 60) 0x3ffff) 60) 0xf80000000000000) 60) 0x0)
def pn_240 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408084810109020 60) 0x212040424080848) 60) 0x101090202120404) 60) 0x240808481010902) 60) 0x21204042408084)
def pn_241 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0xfdf 60) 0xdec000000000000) 60) 0x1fbfb) 60) 0xd80000000000000) 60) 0x0)
def pn_242 : ℕ := (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft (Nat.lor (Nat.shiftLeft 0x408084810108fdf 60) 0xdee040424080848) 60) 0x10109020211fbfb) 60) 0xdc0808481010902) 60) 0x21204042408084)
def m0 : ℕ := Nat.sub (Nat.shiftLeft 1 20) 1
def w0 : List W := mkIw 158118 131334 []
abbrev f0 := fnN true 158118 131334 26784 m0 0
abbrev r0 := rsN m0 0 0 5 w0
lemma c0 : chkN 158118 131334 26784 m0 0 0 5 [] w0 = true := by decide +kernel
lemma q1: Q r0 (f0 5) := by decide +kernel
lemma s0 : SubR 158118 5 := pSub c0 ball_nil q1
def m1 : ℕ := Nat.sub (Nat.shiftLeft 1 20) 1
def w1 : List W := mkIw 183084 164108 []
abbrev f1 := fnN true 183084 164108 18976 m1 0
abbrev r1 := rsN m1 0 0 5 w1
lemma c1 : chkN 183084 164108 18976 m1 0 0 5 [] w1 = true := by decide +kernel
lemma q2: Q r1 (f1 5) := by decide +kernel
lemma s1 : SubR 183084 5 := pSub c1 ball_nil q2
lemma s2 : SubR 11182122 5 :=
  permSubRefuteBy [(9,11),(8,9),(8,23),(8,14),(11,21),(9,19),(8,13),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1
lemma s3 : SubR 11714604 5 :=
  permSubRefuteBy [(11,23),(9,21),(8,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1
lemma s4 : SubR 3728256 5 :=
  permSubRefuteBy [(2,5),(1,5),(2,21),(2,17),(1,20),(1,11),(5,19),(2,15),(1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s5 : SubR 10119552 5 :=
  permSubRefuteBy [(5,23),(2,20),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s6 : SubR 637536678 5 :=
  permSubRefuteBy [(14,15),(17,29),(15,26),(14,25),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1
lemma s7 : SubR 738200364 5 :=
  permSubRefuteBy [(17,29),(15,27),(14,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1
lemma s8 : SubR 637689894 5 :=
  permSubRefuteBy [(2,3),(2,8),(3,29),(5,11),(8,9),(11,26),(9,25),(8,13),(5,14),(1,3),(2,17),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1
lemma s9 : SubR 234939264 5 :=
  permSubRefuteBy [(1,5),(2,27),(2,8),(1,11),(11,26),(1,14),(8,17),(7,13),(5,25),(2,15),(1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s10 : SubR 637692288 5 :=
  permSubRefuteBy [(2,5),(11,14),(8,17),(7,13),(5,29),(2,26),(1,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s11 : SubR 749731884 5 :=
  permSubRefuteBy [(17,29),(15,27),(14,26),(11,23),(9,21),(8,20)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1
lemma s12 : SubR 647498112 5 :=
  permSubRefuteBy [(14,15),(2,5),(17,29),(15,26),(14,25),(2,23),(2,9),(5,20),(3,19),(2,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1
lemma s13 : SubR 238608384 5 :=
  permSubRefuteBy [(2,5),(2,3),(3,14),(5,17),(3,15),(17,27),(8,15),(11,14),(2,9),(11,26),(9,25),(8,21),(5,20),(3,19),(2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1
lemma s14 : SubR 647651328 5 :=
  permSubRefuteBy [(2,3),(5,14),(5,17),(3,15),(8,17),(15,29),(11,14),(2,9),(11,26),(9,25),(8,23),(5,20),(3,19),(2,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1
lemma s15 : SubR 11811205131 5 :=
  permSubRefuteBy [(13,14),(13,17),(17,33),(14,31),(7,13),(7,11),(11,30),(8,15),(7,12),(2,3),(0,2),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s16 : SubR 39728599077 5 :=
  permSubRefuteBy [(2,5),(1,2),(1,35),(1,13),(5,32),(2,30),(1,12),(5,11),(2,8),(0,1),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s17 : SubR 40802344998 5 :=
  permSubRefuteBy [(11,35),(8,32),(7,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s18 : SubR 44023582761 5 :=
  permSubRefuteBy [(13,14),(1,17),(14,35),(13,33),(1,30),(2,15),(5,12),(5,7),(2,8),(2,3),(0,1),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s19 : SubR 13958697792 5 :=
  permSubRefuteBy [(2,5),(1,2),(1,33),(1,17),(5,32),(5,13),(2,30),(2,11),(1,15),(1,7),(5,12),(2,9),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s20 : SubR 39728601408 5 :=
  permSubRefuteBy [(2,5),(1,5),(2,35),(2,13),(1,32),(1,7),(5,30),(2,12),(1,6)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s21 : SubR 11814043659 5 :=
  permSubRefuteBy [(13,17),(7,11),(17,33),(14,31),(13,30),(11,21),(8,19),(7,18),(1,3),(0,1),(1,2),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s22 : SubR 15036112896 5 :=
  permSubRefuteBy [(8,11),(7,8),(5,7),(2,5),(1,2),(1,33),(1,17),(11,32),(8,31),(7,21),(5,20),(2,19),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s23 : SubR 39738298368 5 :=
  permSubRefuteBy [(1,5),(2,11),(5,8),(2,7),(1,35),(1,13),(11,32),(8,30),(7,23),(5,20),(2,18),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s24 : SubR 40812306432 5 :=
  permSubRefuteBy [(11,35),(8,32),(7,31),(5,23),(2,20),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s25 : SubR 7633633287 5 :=
  permSubRefuteBy [(14,15),(14,17),(8,9),(8,11),(17,32),(15,31),(14,30),(11,26),(9,25),(8,24),(0,1),(1,3),(1,2),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1
lemma s26 : SubR 14176747533 5 :=
  permSubRefuteBy [(14,17),(8,11),(17,33),(15,32),(14,30),(11,27),(9,26),(8,24),(2,3),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1
lemma s27 : SubR 38168166435 5 :=
  permSubRefuteBy [(13,17),(1,2),(17,35),(14,31),(13,30),(2,29),(1,25),(5,24),(5,7),(0,2),(1,8),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s28 : SubR 41439723558 5 :=
  permSubRefuteBy [(11,17),(9,14),(8,15),(17,35),(15,32),(14,31),(11,29),(9,26),(8,25),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1
lemma s29 : SubR 44711280681 5 :=
  permSubRefuteBy [(13,17),(17,35),(14,33),(13,30),(1,29),(2,27),(5,24),(5,7),(2,8),(2,3),(0,1),(0,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s30 : SubR 47982837804 5 :=
  permSubRefuteBy [(11,17),(9,15),(8,14),(17,35),(15,33),(14,32),(11,29),(9,27),(8,26)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1
lemma s31 : SubR 11995754496 5 :=
  permSubRefuteBy [(13,14),(13,17),(1,13),(17,33),(2,8),(14,31),(7,13),(1,11),(11,30),(8,27),(7,25),(5,24),(2,15),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s32 : SubR 38168309760 5 :=
  permSubRefuteBy [(2,13),(1,2),(2,5),(8,17),(14,35),(7,13),(1,11),(11,31),(8,30),(7,29),(5,25),(2,24),(1,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s33 : SubR 11998593024 5 :=
  permSubRefuteBy [(13,17),(5,7),(2,8),(1,11),(17,33),(14,31),(13,30),(11,27),(8,25),(7,24),(5,21),(2,19),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s34 : SubR 15270936576 5 :=
  permSubRefuteBy [(11,17),(9,14),(8,15),(2,3),(17,33),(15,32),(14,31),(11,27),(9,26),(8,25),(5,21),(3,20),(2,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1
lemma s35 : SubR 38177341440 5 :=
  permSubRefuteBy [(13,17),(5,7),(2,8),(1,11),(17,35),(14,31),(13,30),(11,29),(8,25),(7,24),(5,23),(2,19),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s36 : SubR 40358903808 5 :=
  permSubRefuteBy [(5,17),(2,14),(1,13),(5,11),(2,8),(1,7),(17,35),(14,32),(13,30),(11,29),(8,26),(7,24),(5,23),(2,20),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s0
lemma s37 : SubR 41449684992 5 :=
  permSubRefuteBy [(11,17),(9,14),(8,15),(2,3),(17,35),(15,32),(14,31),(11,29),(9,26),(8,25),(5,23),(3,20),(2,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s1
def l38 : List (ℕ × ℕ) := [(183084,6)]
def g38 : ℕ := 0x20
def b38 : ℕ := 0x20
def m38 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w38 : List W := mkIw 187245 164108 l38
abbrev f38 := fnN true 187245 164108 23137 m38 g38
abbrev r38 := rsN m38 g38 b38 6 w38
lemma c38 : chkN 187245 164108 23137 m38 g38 b38 6 l38 w38 = true := by decide +kernel
lemma q3: Q r38 (f38 6) := by decide +kernel
lemma s38 : SubR 187245 6 := pSub c38 (ball_cons s1 ball_nil) q3
def l39 : List (ℕ × ℕ) := [(183084,6),(158118,6)]
def g39 : ℕ := 0x820
def b39 : ℕ := 0x820
def m39 : ℕ := Nat.sub (Nat.shiftLeft 1 36) 1
def w39 : List W := mkIw 191406 164110 l39
lemma s39 : SubR 191406 6 :=
  eSub 191406 164110 27296 m39 g39 b39 6 l39 w39 (by decide +kernel) (ball_cons s1 (ball_cons s0 ball_nil)) (by decide +kernel)
lemma s40 : SubR 249660 6 :=
  permSubRefuteBy [(12,16),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s41 : SubR 11448363 6 :=
  permSubRefuteBy [(9,11),(8,9),(6,8),(6,23),(6,14),(11,21),(9,19),(8,18),(6,13),(1,2)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s42 : SubR 11980845 6 :=
  permSubRefuteBy [(11,23),(9,21),(8,20),(6,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
def l43 : List (ℕ × ℕ) := [(11182122,6),(11714604,6)]
def g43 : ℕ := 0x820
def b43 : ℕ := 0x820
def m43 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w43 : List W := mkIw 12247086 1736718 l43
abbrev f43 := fnN true 12247086 1736718 10510368 m43 g43
abbrev r43 := rsN m43 g43 b43 6 w43
lemma c43 : chkN 12247086 1736718 10510368 m43 g43 b43 6 l43 w43 = true := by decide +kernel
lemma q4: Q r43 (f43 6) := by decide +kernel
lemma s43 : SubR 12247086 6 := pSub c43 (ball_cons s2 (ball_cons s3 ball_nil)) q4
lemma s44 : SubR 15441978 6 :=
  permSubRefuteBy [(6,11),(9,11),(8,9),(8,12),(6,23),(6,14),(12,22),(11,21),(9,19),(8,16),(6,13),(0,4),(0,2),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
def l45 : List (ℕ × ℕ) := [(3728256,6),(10119552,6)]
def g45 : ℕ := 0x820
def b45 : ℕ := 0x820
def m45 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w45 : List W := mkIw 12249984 1736960 l45
abbrev f45 := fnN true 12249984 1736960 10513024 m45 g45
abbrev r45 := rsN m45 g45 b45 6 w45
lemma c45 : chkN 12249984 1736960 10513024 m45 g45 b45 6 l45 w45 = true := by decide +kernel
lemma q5: Q r45 (f45 6) := by decide +kernel
lemma s45 : SubR 12249984 6 := pSub c45 (ball_cons s4 (ball_cons s5 ball_nil)) q5
def l46 : List (ℕ × ℕ) := [(3728256,6)]
def g46 : ℕ := 0x20
def b46 : ℕ := 0x20
def m46 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w46 : List W := mkIw 3728270 1605902 l46
abbrev f46 := fnN true 3728270 1605902 2122368 m46 g46
abbrev r46 := rsN m46 g46 b46 6 w46
lemma c46 : chkN 3728270 1605902 2122368 m46 g46 b46 6 l46 w46 = true := by decide +kernel
lemma q6: Q r46 (f46 6) := by decide +kernel
lemma s46 : SubR 3728270 6 := pSub c46 (ball_cons s4 ball_nil) q6
lemma s47 : SubR 11184810 6 :=
  permSubRefuteBy [(8,17),(2,5),(11,23),(11,14),(2,21),(6,11),(0,5),(8,19),(2,12),(6,13),(5,9),(2,7),(0,15),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s48 : SubR 654313959 6 :=
  permSubRefuteBy [(14,15),(17,29),(15,26),(14,25),(12,24),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s49 : SubR 754977645 6 :=
  permSubRefuteBy [(17,29),(15,27),(14,26),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s50 : SubR 905973174 6 :=
  permSubRefuteBy [(12,15),(17,29),(15,28),(14,26),(12,25),(6,10),(6,9),(6,7),(0,4),(0,3),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s51 : SubR 1006636860 6 :=
  permSubRefuteBy [(12,15),(12,14),(17,29),(15,28),(14,27),(12,26),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s52 : SubR 654471207 6 :=
  permSubRefuteBy [(2,3),(0,2),(2,8),(3,29),(5,11),(0,9),(0,6),(11,26),(9,25),(8,24),(6,13),(5,14),(1,3),(2,17),(1,15),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
def l53 : List (ℕ × ℕ) := [(637689894,6)]
def g53 : ℕ := 0x20
def b53 : ℕ := 0x20
def m53 : ℕ := Nat.sub (Nat.shiftLeft 1 32) 1
def w53 : List W := mkIw 771940398 704806926 l53
abbrev f53 := fnN true 771940398 704806926 67133472 m53 g53
abbrev r53 := rsN m53 g53 b53 6 w53
lemma c53 : chkN 771940398 704806926 67133472 m53 g53 b53 6 l53 w53 = true := by decide +kernel
lemma q7: Q r53 (f53 6) := by decide +kernel
lemma s53 : SubR 771940398 6 := pSub c53 (ball_cons s8 ball_nil) q7
lemma s54 : SubR 234939278 6 :=
  permSubRefuteBy [(20,21),(21,27),(20,26),(19,25),(9,14),(8,15),(7,13),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
def l55 : List (ℕ × ℕ) := [(637536678,6),(637689894,6),(158118,6),(637692288,6)]
def g55 : ℕ := 0x820820
def b55 : ℕ := 0x861861
def m55 : ℕ := Nat.sub (Nat.shiftLeft 1 36) 1
def w55 : List W := mkIw 637692326 570556678 l55
abbrev f55 := fnN true 637692326 570556678 67135648 m55 g55
abbrev r55 := rsN m55 g55 b55 7 w55
lemma c55 : chkN 637692326 570556678 67135648 m55 g55 b55 7 l55 w55 = true := by decide +kernel
lemma q8: Q r55 (f55 7) := by decide +kernel
lemma s55 : SubR 637692326 7 := pSub c55 (ball_cons s6 (ball_cons s8 (ball_cons s0 (ball_cons s10 ball_nil)))) q8
lemma s56 : SubR 738380588 6 :=
  permSubRefuteBy [(2,20),(14,20),(2,29),(14,27),(20,26),(2,11),(2,19),(1,2),(13,14),(9,13),(11,23),(5,9),(1,17),(5,21),(2,15),(1,8)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s43
lemma s57 : SubR 766771245 6 :=
  permSubRefuteBy [(17,29),(15,27),(14,26),(12,24),(11,23),(9,21),(8,20),(6,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s58 : SubR 783810606 6 :=
  permSubRefuteBy [(14,17),(13,15),(17,23),(15,21),(14,20),(13,19),(5,26),(3,25),(2,29),(1,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s53
lemma s59 : SubR 255591360 6 :=
  permSubRefuteBy [(14,15),(2,5),(0,2),(17,27),(15,26),(14,25),(12,24),(0,21),(0,11),(0,9),(5,20),(3,19),(2,18),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s60 : SubR 511182720 6 :=
  permSubRefuteBy [(12,17),(12,15),(2,5),(17,28),(15,27),(14,26),(12,25),(0,22),(2,6),(0,11),(0,9),(6,21),(5,20),(3,19),(2,10),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s61 : SubR 664537536 6 :=
  permSubRefuteBy [(14,15),(2,5),(0,2),(17,29),(15,26),(14,25),(12,24),(0,23),(0,9),(5,20),(3,19),(2,18),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s62 : SubR 920128896 6 :=
  permSubRefuteBy [(12,15),(0,5),(2,5),(17,29),(15,28),(14,26),(12,25),(2,6),(0,23),(0,9),(6,22),(5,20),(3,19),(2,10),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s63 : SubR 238551950 6 :=
  permSubRefuteBy [(21,29),(13,21),(1,17),(13,25),(17,20),(13,19),(8,13),(9,14),(2,8),(5,26),(5,7),(2,15),(2,3),(1,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s53
lemma s64 : SubR 255651840 6 :=
  permSubRefuteBy [(2,5),(0,3),(2,14),(5,17),(3,15),(2,12),(17,27),(8,15),(11,14),(0,9),(6,12),(11,26),(9,25),(8,24),(6,21),(5,20),(3,19),(2,18),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s65 : SubR 664694784 6 :=
  permSubRefuteBy [(2,5),(3,5),(0,5),(2,14),(5,17),(3,15),(2,12),(8,17),(15,29),(11,14),(0,9),(6,12),(11,26),(9,25),(8,24),(6,23),(5,20),(3,19),(2,18),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s66 : SubR 783998976 6 :=
  permSubRefuteBy [(2,5),(1,3),(17,20),(15,19),(14,23),(13,21),(5,29),(3,27),(2,26),(1,25)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s43
lemma s67 : SubR 238608398 6 :=
  permSubRefuteBy [(5,21),(5,29),(17,20),(13,26),(5,19),(2,15),(1,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s53
lemma s68 : SubR 715825194 6 :=
  permSubRefuteBy [(14,23),(14,26),(15,29),(14,21),(5,13),(3,25),(2,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s53
lemma s69 : SubR 238609280 7 :=
  permSubRefuteBy [(27,29),(2,5),(1,5),(2,21),(2,17),(1,20),(1,11),(5,19),(2,15),(1,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s55
lemma s70 : SubR 647653760 7 :=
  permSubRefuteBy [(5,23),(2,20),(1,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s55
def l71 : List (ℕ × ℕ) := [(39728599077,6),(40802344998,6)]
def g71 : ℕ := 0x820
def b71 : ℕ := 0x820
def m71 : ℕ := Nat.sub (Nat.shiftLeft 1 35) 1
def w71 : List W := mkIw 41876090919 5368840198 l71
lemma s71 : SubR 41876090919 6 :=
  eSub 41876090919 5368840198 36507250721 m71 g71 b71 6 l71 w71 (by decide +kernel) (ball_cons s16 (ball_cons s17 ball_nil)) (by decide +kernel)
lemma s72 : SubR 46171074603 6 :=
  permSubRefuteBy [(14,33),(17,30),(14,32),(14,15),(13,31),(12,35),(2,3),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s71
lemma s73 : SubR 48318566445 7 :=
  permSubRefuteBy [(11,29),(5,17),(29,35),(17,33),(11,32),(8,17),(2,11),(8,26),(5,30),(8,14),(11,15),(8,12),(3,5),(5,7),(1,3),(2,25),(0,1),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s55
lemma s74 : SubR 48318569280 6 :=
  permSubRefuteBy [(23,35),(21,33),(20,32),(19,30),(12,13),(6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s45
lemma s75 : SubR 13958697805 6 :=
  permSubRefuteBy [(2,14),(8,14),(2,33),(2,17),(5,14),(8,32),(5,11),(11,30),(8,13),(1,8),(5,12),(5,7),(5,6),(2,15),(2,3),(0,1),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s39
lemma s76 : SubR 16110059535 6 :=
  permSubRefuteBy [(3,21),(9,15),(7,21),(3,13),(15,33),(7,32),(13,31),(9,30),(3,18),(0,7),(3,8),(1,20),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s77 : SubR 16110120960 6 :=
  permSubRefuteBy [(33,35),(2,5),(1,2),(0,1),(0,21),(0,17),(5,20),(2,19),(1,18),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s71
lemma s78 : SubR 41886314496 6 :=
  permSubRefuteBy [(5,23),(2,20),(1,19),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s71
lemma s79 : SubR 11814088715 6 :=
  permSubRefuteBy [(33,35),(5,21),(5,17),(21,31),(1,17),(17,19),(5,30),(13,18),(0,13),(5,15),(1,32),(1,3),(1,2),(0,14)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s71
lemma s80 : SubR 45108338730 6 :=
  permSubRefuteBy [(0,6),(6,12),(6,11),(5,6),(6,17),(8,17),(0,2),(2,35),(2,14),(12,33),(11,31),(5,23),(8,21),(6,19),(5,9),(2,13),(0,15),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s81 : SubR 16357785615 6 :=
  permSubRefuteBy [(13,14),(14,17),(17,20),(15,21),(14,19),(13,23),(23,33),(21,32),(20,31),(19,30),(17,27),(15,26),(14,25),(13,24),(2,3),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s43
lemma s82 : SubR 42530242599 7 :=
  permSubRefuteBy [(11,17),(8,29),(8,14),(17,35),(14,32),(5,31),(11,30),(8,24),(0,5),(5,7),(2,25),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s55
lemma s83 : SubR 49073356845 7 :=
  permSubRefuteBy [(5,17),(8,29),(2,11),(2,35),(8,14),(17,33),(14,32),(5,30),(11,27),(8,24),(3,5),(5,7),(1,3),(2,25),(0,1),(0,13)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s55
lemma s84 : SubR 16357786560 6 :=
  permSubRefuteBy [(20,21),(14,15),(23,33),(21,32),(20,31),(19,30),(17,27),(15,26),(14,25),(13,24),(6,11),(6,9),(6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s45
lemma s85 : SubR 49073359680 6 :=
  permSubRefuteBy [(23,35),(21,33),(20,32),(19,30),(17,29),(15,27),(14,26),(13,24),(6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s45
lemma s86 : SubR 7633633735 6 :=
  permSubRefuteBy [(8,14),(2,17),(2,11),(17,32),(8,31),(14,30),(5,26),(11,25),(2,24),(1,8),(5,13),(5,7),(5,6),(0,2),(2,3),(1,15),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s39
lemma s87 : SubR 14176748365 6 :=
  permSubRefuteBy [(8,14),(8,17),(5,11),(17,33),(2,32),(14,30),(8,27),(11,26),(8,13),(1,8),(5,24),(5,7),(5,6),(2,15),(2,3),(0,1),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s39
lemma s88 : SubR 16357847040 6 :=
  permSubRefuteBy [(13,17),(13,15),(17,20),(14,23),(13,19),(15,21),(23,33),(21,32),(20,31),(19,30),(17,27),(8,15),(11,14),(7,13),(7,9),(11,26),(9,25),(8,24),(7,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s45
lemma s89 : SubR 7633661959 6 :=
  permSubRefuteBy [(2,14),(8,14),(5,14),(8,17),(5,11),(17,32),(2,31),(0,14),(5,12),(6,12),(11,30),(0,26),(8,25),(6,24),(5,13),(1,2),(2,3),(1,15),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s38
lemma s90 : SubR 15267323918 6 :=
  permSubRefuteBy [(14,15),(14,20),(15,21),(13,19),(21,33),(20,32),(19,31),(8,15),(9,14),(7,13),(9,27),(8,26),(7,25),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s46
lemma s91 : SubR 38168309795 6 :=
  permSubRefuteBy [(5,35),(2,29),(2,32),(2,14),(1,17),(14,25),(5,31),(5,13),(0,5),(2,24),(1,30),(0,12)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s71
lemma s92 : SubR 41439879206 7 :=
  permSubRefuteBy [(11,35),(8,32),(7,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s55
lemma s93 : SubR 14176801600 6 :=
  permSubRefuteBy [(14,20),(8,20),(8,17),(17,23),(23,33),(14,32),(20,30),(8,27),(17,26),(14,21),(11,24),(9,11),(11,12),(9,13),(8,19),(6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s45
lemma s94 : SubR 15267324800 6 :=
  permSubRefuteBy [(11,20),(14,17),(8,11),(23,33),(14,32),(20,31),(8,27),(17,26),(8,19),(13,14),(7,13),(11,25),(7,21),(8,15),(7,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s45
lemma s95 : SubR 40349358400 6 :=
  permSubRefuteBy [(14,20),(8,20),(8,17),(17,23),(23,35),(14,32),(20,30),(8,29),(15,17),(15,26),(14,21),(11,24),(11,13),(9,12),(8,19),(6,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s45
lemma s96 : SubR 16361717760 7 :=
  permSubRefuteBy [(11,29),(5,11),(5,17),(29,33),(8,11),(2,5),(8,14),(5,25),(1,2),(1,13),(17,32),(14,31),(13,30),(11,27),(8,24),(7,21),(5,20),(2,19),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s55
lemma s97 : SubR 42540466176 7 :=
  permSubRefuteBy [(11,17),(8,29),(2,5),(8,14),(5,25),(1,2),(1,13),(17,35),(14,32),(13,31),(11,30),(8,24),(7,23),(5,20),(2,19),(1,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s55
lemma s98 : SubR 49085153280 6 :=
  permSubRefuteBy [(21,23),(20,23),(19,21),(17,20),(15,23),(14,21),(13,20),(11,23),(9,21),(8,20),(19,35),(17,33),(15,32),(14,30),(13,29),(11,27),(9,26),(8,24),(7,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s45
lemma s99 : SubR 15270936590 6 :=
  permSubRefuteBy [(2,14),(2,26),(26,33),(14,17),(5,26),(5,29),(13,14),(1,13),(5,25),(17,32),(2,31),(14,21),(13,20),(5,19),(2,15),(2,3),(1,27)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s53
lemma s100 : SubR 11998638080 6 :=
  permSubRefuteBy [(33,35),(27,32),(2,17),(5,31),(1,2),(1,13),(17,25),(13,30),(14,24),(0,13),(5,21),(2,19),(1,18),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s71
lemma s101 : SubR 15270993920 7 :=
  permSubRefuteBy [(13,14),(13,33),(5,13),(1,2),(13,26),(5,29),(2,25),(17,32),(1,8),(11,14),(7,13),(11,31),(8,27),(7,21),(5,20),(2,19),(1,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s55
lemma s102 : SubR 38177484800 6 :=
  permSubRefuteBy [(29,32),(2,5),(5,14),(2,31),(17,30),(14,25),(0,13),(5,24),(2,23),(1,19),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s71
def l103 : List (ℕ × ℕ) := [(191406,7),(187245,7)]
def g103 : ℕ := 0x820
def b103 : ℕ := 0x820
def m103 : ℕ := Nat.sub (Nat.shiftLeft 1 54) 1
def w103 : List W := mkIw 195567 164110 l103
lemma s103 : SubR 195567 7 :=
  eSub 195567 164110 31457 m103 g103 b103 7 l103 w103 (by decide +kernel) (ball_cons s39 (ball_cons s38 ball_nil)) (by decide +kernel)
lemma s104 : SubR 257982 7 :=
  permSubRefuteBy [(12,16),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s103
def l105 : List (ℕ × ℕ) := [(12247086,7),(11448363,7),(11980845,7)]
def g105 : ℕ := 0x20820
def b105 : ℕ := 0x20820
def m105 : ℕ := Nat.sub (Nat.shiftLeft 1 56) 1
def w105 : List W := mkIw 12513327 1736718 l105
lemma s105 : SubR 12513327 7 :=
  eSub 12513327 1736718 10776609 m105 g105 b105 7 l105 w105 (by decide +kernel) (ball_cons s43 (ball_cons s41 (ball_cons s42 ball_nil))) (by decide +kernel)
lemma s106 : SubR 16506942 7 :=
  permSubRefuteBy [(18,22),(12,16),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s105
def l107 : List (ℕ × ℕ) := [(3728270,7),(3728256,6)]
def g107 : ℕ := 0x820
def b107 : ℕ := 0x860
def m107 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w107 : List W := mkIw 3994575 1605902 l107
abbrev f107 := fnN true 3994575 1605902 2388673 m107 g107
abbrev r107 := rsN m107 g107 b107 7 w107
lemma c107 : chkN 3994575 1605902 2388673 m107 g107 b107 7 l107 w107 = true := by decide +kernel
lemma q9: Q r107 (f107 7) := by decide +kernel
lemma s107 : SubR 3994575 7 := pSub c107 (ball_cons s46 (ball_cons s4 ball_nil)) q9
lemma s108 : SubR 7989150 7 :=
  permSubRefuteBy [(18,22),(12,16),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s107
def l109 : List (ℕ × ℕ) := [(3728270,7),(191406,7),(12247086,7),(12249984,7),(11184810,7),(183084,6),(11182122,6),(11714604,6),(158118,6),(3728256,6),(10119552,6)]
def g109 : ℕ := 0x20820820820820820
def b109 : ℕ := 0x228a28a28a1861861
def m109 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w109 : List W := mkIw 12250030 1736974 l109
abbrev f109 := fnN true 12250030 1736974 10513056 m109 g109
abbrev r109 := rsN m109 g109 b109 8 w109
lemma c109 : chkN 12250030 1736974 10513056 m109 g109 b109 8 l109 w109 = true := by decide +kernel
lemma q10: Q r109 (f109 8) := by decide +kernel
lemma s109 : SubR 12250030 8 := pSub c109 (ball_cons s46 (ball_cons s39 (ball_cons s43 (ball_cons s45 (ball_cons s47 (ball_cons s1 (ball_cons s2 (ball_cons s3 (ball_cons s0 (ball_cons s4 (ball_cons s5 ball_nil))))))))))) q10
def l110 : List (ℕ × ℕ) := [(771940398,7),(654471207,7)]
def g110 : ℕ := 0x820
def b110 : ℕ := 0x820
def m110 : ℕ := Nat.sub (Nat.shiftLeft 1 56) 1
def w110 : List W := mkIw 788721711 704806926 l110
lemma s110 : SubR 788721711 7 :=
  eSub 788721711 704806926 83914785 m110 g110 b110 7 l110 w110 (by decide +kernel) (ball_cons s53 (ball_cons s52 ball_nil)) (by decide +kernel)
lemma s111 : SubR 251720655 7 :=
  permSubRefuteBy [(20,21),(21,27),(20,26),(19,25),(18,24),(9,14),(8,15),(7,13),(6,12),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s107
lemma s112 : SubR 503441310 7 :=
  permSubRefuteBy [(18,21),(18,19),(21,28),(20,27),(19,26),(18,25),(6,16),(6,12),(9,14),(8,15),(7,13),(6,10),(2,3),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s107
def l113 : List (ℕ × ℕ) := [(738380588,7),(187245,7),(754977645,7)]
def g113 : ℕ := 0x20820
def b113 : ℕ := 0x20820
def m113 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w113 : List W := mkIw 755161965 671252748 l113
abbrev f113 := fnN true 755161965 671252748 83909217 m113 g113
abbrev r113 := rsN m113 g113 b113 7 w113
lemma c113 : chkN 755161965 671252748 83909217 m113 g113 b113 7 l113 w113 = true := by decide +kernel
lemma q11: Q r113 (f113 7) := by decide +kernel
lemma s113 : SubR 755161965 7 := pSub c113 (ball_cons s56 (ball_cons s38 (ball_cons s49 ball_nil))) q11
def l114 : List (ℕ × ℕ) := [(637692326,8),(234939278,7),(771940398,7),(738380588,7),(183084,6),(738200364,6),(234939264,6)]
def g114 : ℕ := 0x20820820820
def b114 : ℕ := 0x228a2861860
def m114 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w114 : List W := mkIw 771943342 704807182 l114
abbrev f114 := fnN true 771943342 704807182 67136160 m114 g114
abbrev r114 := rsN m114 g114 b114 8 w114
lemma c114 : chkN 771943342 704807182 67136160 m114 g114 b114 8 l114 w114 = true := by decide +kernel
lemma q12: Q r114 (f114 8) := by decide +kernel
lemma s114 : SubR 771943342 8 := pSub c114 (ball_cons s55 (ball_cons s54 (ball_cons s53 (ball_cons s56 (ball_cons s1 (ball_cons s7 (ball_cons s9 ball_nil))))))) q12
lemma s115 : SubR 1006882620 7 :=
  permSubRefuteBy [(24,28),(12,16),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s113
lemma s116 : SubR 800849967 7 :=
  permSubRefuteBy [(14,17),(13,15),(17,23),(15,21),(14,20),(13,19),(12,18),(5,26),(3,25),(2,29),(1,27),(0,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s110
lemma s117 : SubR 1056440382 7 :=
  permSubRefuteBy [(0,28),(13,14),(13,17),(12,15),(17,23),(15,22),(14,21),(13,20),(12,19),(5,26),(0,24),(3,25),(2,29),(1,27),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s110
def l118 : List (ℕ × ℕ) := [(238551950,7),(255591360,7)]
def g118 : ℕ := 0x820
def b118 : ℕ := 0x820
def m118 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w118 : List W := mkIw 255591375 169345294 l118
abbrev f118 := fnN true 255591375 169345294 86246081 m118 g118
abbrev r118 := rsN m118 g118 b118 7 w118
lemma c118 : chkN 255591375 169345294 86246081 m118 g118 b118 7 l118 w118 = true := by decide +kernel
lemma q13: Q r118 (f118 7) := by decide +kernel
lemma s118 : SubR 255591375 7 := pSub c118 (ball_cons s63 (ball_cons s59 ball_nil)) q13
def l119 : List (ℕ × ℕ) := [(783810606,7),(238551950,7),(637536678,6),(738200364,6),(647498112,6)]
def g119 : ℕ := 0x20820820
def b119 : ℕ := 0x21861820
def m119 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w119 : List W := mkIw 783813550 706216206 l119
lemma s119 : SubR 783813550 7 :=
  eSub 783813550 706216206 77597344 m119 g119 b119 7 l119 w119 (by decide +kernel) (ball_cons s58 (ball_cons s63 (ball_cons s6 (ball_cons s7 (ball_cons s12 ball_nil))))) (by decide +kernel)
lemma s120 : SubR 1056694272 7 :=
  permSubRefuteBy [(0,2),(1,2),(2,5),(2,3),(1,12),(0,29),(17,20),(0,18),(15,19),(14,23),(13,21),(12,28),(5,27),(3,26),(2,25),(1,22),(0,16)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s105
lemma s121 : SubR 255651855 7 :=
  permSubRefuteBy [(21,26),(20,27),(19,25),(18,24),(8,9),(9,15),(8,14),(7,13),(6,12),(2,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s118
lemma s122 : SubR 732868651 7 :=
  permSubRefuteBy [(3,29),(2,3),(1,9),(2,7),(1,23),(3,8),(0,6),(9,27),(8,25),(7,26),(6,24),(9,17),(8,15),(7,13),(6,12),(2,21),(3,19),(2,5),(1,20),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s118
def l123 : List (ℕ × ℕ) := [(771940398,7),(783810606,7),(238608398,7),(715825194,7),(12247086,7),(783998976,7),(11182122,6),(11714604,6),(637689894,6),(749731884,6),(238608384,6),(647651328,6)]
def g123 : ℕ := 0x820820820820820820
def b123 : ℕ := 0x8a28a28a2861861861
def m123 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w123 : List W := mkIw 783999022 706379790 l123
abbrev f123 := fnN true 783999022 706379790 77619232 m123 g123
abbrev r123 := rsN m123 g123 b123 8 w123
lemma c123 : chkN 783999022 706379790 77619232 m123 g123 b123 8 l123 w123 = true := by decide +kernel
lemma q14: Q r123 (f123 8) := by decide +kernel
lemma s123 : SubR 783999022 8 := pSub c123 (ball_cons s53 (ball_cons s58 (ball_cons s67 (ball_cons s68 (ball_cons s43 (ball_cons s66 (ball_cons s2 (ball_cons s3 (ball_cons s8 (ball_cons s11 (ball_cons s13 (ball_cons s14 ball_nil)))))))))))) q14
lemma s124 : SubR 920346678 7 :=
  permSubRefuteBy [(0,2),(2,28),(0,5),(3,25),(0,26),(3,24),(5,29),(2,27),(2,8),(6,8),(0,23),(5,11),(6,9),(3,22),(11,20),(9,19),(8,16),(6,13),(5,14),(3,12),(3,4),(2,17),(0,15),(0,1)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s113
lemma s125 : SubR 988520506 7 :=
  permSubRefuteBy [(0,3),(0,29),(3,28),(1,9),(0,6),(2,7),(1,23),(3,8),(0,22),(9,27),(8,24),(7,25),(6,26),(9,17),(8,16),(7,15),(6,13),(2,21),(0,18),(3,19),(2,5),(1,20),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s118
lemma s126 : SubR 1022607420 7 :=
  permSubRefuteBy [(24,28),(6,11),(6,12),(12,23),(11,22),(9,21),(8,20),(6,16),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s113
def l127 : List (ℕ × ℕ) := [(238609280,8),(3728270,7),(234939278,7),(238551950,7),(238608398,7)]
def g127 : ℕ := 0x20820820
def b127 : ℕ := 0x21861860
def m127 : ℕ := Nat.sub (Nat.shiftLeft 1 54) 1
def w127 : List W := mkIw 238609294 169378062 l127
abbrev f127 := fnN true 238609294 169378062 69231232 m127 g127
abbrev r127 := rsN m127 g127 b127 8 w127
lemma c127 : chkN 238609294 169378062 69231232 m127 g127 b127 8 l127 w127 = true := by decide +kernel
lemma q15: Q r127 (f127 8) := by decide +kernel
lemma s127 : SubR 238609294 8 := pSub c127 (ball_cons s69 (ball_cons s46 (ball_cons s54 (ball_cons s63 (ball_cons s67 ball_nil))))) q15
lemma s128 : SubR 715827882 7 :=
  permSubRefuteBy [(21,23),(14,23),(21,26),(2,14),(15,29),(14,19),(11,12),(2,24),(5,13),(3,25),(2,9),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s110
lemma s129 : SubR 33286123551 7 :=
  permSubRefuteBy [(12,14),(14,15),(13,15),(13,17),(17,34),(8,15),(9,14),(7,13),(11,12),(11,33),(9,32),(8,31),(7,30),(6,16),(0,4),(2,3),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s103
def l130 : List (ℕ × ℕ) := [(41876090919,7),(158118,6),(39728601408,6)]
def g130 : ℕ := 0x20820
def b130 : ℕ := 0x21860
def m130 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w130 : List W := mkIw 41876093415 5368840454 l130
lemma s130 : SubR 41876093415 7 :=
  eSub 41876093415 5368840454 36507252961 m130 g130 b130 7 l130 w130 (by decide +kernel) (ball_cons s71 (ball_cons s0 (ball_cons s20 ball_nil))) (by decide +kernel)
def l131 : List (ℕ × ℕ) := [(48318566445,8),(13958697805,7),(48318569280,7),(187245,7),(183084,6),(44023582761,6),(13958697792,6),(39728601408,6)]
def g131 : ℕ := 0x820820820820
def b131 : ℕ := 0x8a28a2861860
def m131 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w131 : List W := mkIw 48318569325 5368873228 l131
abbrev f131 := fnN true 48318569325 5368873228 42949696097 m131 g131
abbrev r131 := rsN m131 g131 b131 8 w131
lemma c131 : chkN 48318569325 5368873228 42949696097 m131 g131 b131 8 l131 w131 = true := by decide +kernel
lemma q16: Q r131 (f131 8) := by decide +kernel
lemma s131 : SubR 48318569325 8 := pSub c131 (ball_cons s73 (ball_cons s75 (ball_cons s74 (ball_cons s38 (ball_cons s1 (ball_cons s18 (ball_cons s19 (ball_cons s20 ball_nil)))))))) q16
lemma s132 : SubR 32220241950 7 :=
  permSubRefuteBy [(6,9),(8,9),(7,8),(7,18),(18,34),(6,12),(12,33),(9,32),(8,31),(7,22),(6,16),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s107
def l133 : List (ℕ × ℕ) := [(46171074603,7),(11814088715,7),(11448363,7),(45108338730,7),(11182122,6),(11811205131,6),(44023582761,6),(11814043659,6)]
def g133 : ℕ := 0x820820820820
def b133 : ℕ := 0x8a28a2861861
def m133 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w133 : List W := mkIw 46182346795 1074429962 l133
abbrev f133 := fnN true 46182346795 1074429962 45107916833 m133 g133
abbrev r133 := rsN m133 g133 b133 8 w133
lemma c133 : chkN 46182346795 1074429962 45107916833 m133 g133 b133 8 l133 w133 = true := by decide +kernel
lemma q17: Q (T r133 20) (f133 8) := by decide +kernel
lemma q18: Q (D r133 20) (f133 8) := by decide +kernel
lemma q19: Q r133 (f133 8) := qa 20 q17 q18
lemma s133 : SubR 46182346795 8 := pSub c133 (ball_cons s72 (ball_cons s79 (ball_cons s41 (ball_cons s80 (ball_cons s2 (ball_cons s15 (ball_cons s18 (ball_cons s21 ball_nil)))))))) q19
lemma s134 : SubR 48330362925 8 :=
  permSubRefuteBy [(11,23),(9,21),(8,20),(6,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s131
lemma s135 : SubR 49404370990 8 :=
  permSubRefuteBy [(11,35),(9,33),(8,32),(7,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s109
lemma s136 : SubR 16110121920 7 :=
  permSubRefuteBy [(33,35),(1,5),(0,2),(1,21),(1,17),(0,20),(0,11),(5,19),(2,18),(1,15),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s130
lemma s137 : SubR 41886316992 7 :=
  permSubRefuteBy [(5,23),(2,20),(1,19),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s130
lemma s138 : SubR 42530245095 8 :=
  permSubRefuteBy [(31,33),(14,15),(17,29),(15,26),(14,25),(12,24),(7,9),(1,3)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s131
lemma s139 : SubR 49073359725 8 :=
  permSubRefuteBy [(17,29),(15,27),(14,26),(12,24)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s131
lemma s140 : SubR 16357847055 8 :=
  permSubRefuteBy [(14,15),(13,14),(14,17),(17,20),(13,21),(14,19),(15,23),(23,33),(21,32),(20,31),(19,30),(17,27),(8,15),(9,14),(7,13),(7,11),(11,26),(9,25),(8,24),(7,12),(2,3),(0,5)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s109
lemma s141 : SubR 32715694110 7 :=
  permSubRefuteBy [(12,15),(12,13),(12,18),(14,20),(15,21),(13,19),(21,34),(20,33),(19,32),(18,31),(8,15),(9,14),(7,13),(12,28),(9,27),(8,26),(7,25),(6,16),(2,3),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s107
def l142 : List (ℕ × ℕ) := [(42530242599,8),(41439879206,8),(41876090919,7),(38168309795,7),(654471207,7),(7633661959,7),(39728599077,6),(38168309760,6)]
def g142 : ℕ := 0x820820820820
def b142 : ℕ := 0x8a2861861820
def m142 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w142 : List W := mkIw 42530402343 5939265542 l142
abbrev f142 := fnN true 42530402343 5939265542 36591136801 m142 g142
abbrev r142 := rsN m142 g142 b142 8 w142
lemma c142 : chkN 42530402343 5939265542 36591136801 m142 g142 b142 8 l142 w142 = true := by decide +kernel
lemma q20: Q r142 (f142 8) := by decide +kernel
lemma s142 : SubR 42530402343 8 := pSub c142 (ball_cons s82 (ball_cons s92 (ball_cons s71 (ball_cons s91 (ball_cons s52 (ball_cons s89 (ball_cons s16 (ball_cons s32 ball_nil)))))))) q20
def l143 : List (ℕ × ℕ) := [(46171074603,7),(38168309795,7),(44711280681,6),(11995754496,6)]
def g143 : ℕ := 0x820820
def b143 : ℕ := 0x861820
def m143 : ℕ := Nat.sub (Nat.shiftLeft 1 64) 1
def w143 : List W := mkIw 46892494891 1778548746 l143
lemma s143 : SubR 46892494891 7 :=
  eSub 46892494891 1778548746 45113946145 m143 g143 b143 7 l143 w143 (by decide +kernel) (ball_cons s72 (ball_cons s91 (ball_cons s29 (ball_cons s31 ball_nil)))) (by decide +kernel)
lemma s144 : SubR 65431388220 7 :=
  permSubRefuteBy [(9,11),(8,9),(8,24),(24,35),(6,12),(12,34),(11,33),(9,32),(8,28),(6,16),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s113
def l145 : List (ℕ × ℕ) := [(16357786560,7),(16357847040,7),(14176801600,7),(15267324800,7)]
def g145 : ℕ := 0x820820
def b145 : ℕ := 0x820820
def m145 : ℕ := Nat.sub (Nat.shiftLeft 1 60) 1
def w145 : List W := mkIw 16357848000 5536514304 l145
lemma s145 : SubR 16357848000 7 :=
  eSub 16357848000 5536514304 10821333696 m145 g145 b145 7 l145 w145 (by decide +kernel) (ball_cons s84 (ball_cons s88 (ball_cons s93 (ball_cons s94 ball_nil)))) (by decide +kernel)
lemma s146 : SubR 42530404800 7 :=
  permSubRefuteBy [(33,35),(27,29),(15,17),(9,11)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s145
def l147 : List (ℕ × ℕ) := [(48318569280,7),(49073359680,7),(14176801600,7),(40349358400,7)]
def g147 : ℕ := 0x820820
def b147 : ℕ := 0x820820
def m147 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w147 : List W := mkIw 49073544000 6039961856 l147
abbrev f147 := fnN true 49073544000 6039961856 43033582144 m147 g147
abbrev r147 := rsN m147 g147 b147 7 w147
lemma c147 : chkN 49073544000 6039961856 43033582144 m147 g147 b147 7 l147 w147 = true := by decide +kernel
lemma q21: Q r147 (f147 7) := by decide +kernel
lemma s147 : SubR 49073544000 7 := pSub c147 (ball_cons s74 (ball_cons s85 (ball_cons s93 (ball_cons s95 ball_nil)))) q21
lemma s148 : SubR 7633662407 7 :=
  permSubRefuteBy [(2,14),(2,8),(5,14),(5,17),(2,11),(17,32),(8,31),(0,14),(6,12),(11,30),(0,26),(1,8),(6,13),(6,7),(5,25),(2,24),(2,3),(1,15),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s103
def l149 : List (ℕ × ℕ) := [(13958697805,7),(14176748365,7),(14176801600,7)]
def g149 : ℕ := 0x20820
def b149 : ℕ := 0x20820
def m149 : ℕ := Nat.sub (Nat.shiftLeft 1 56) 1
def w149 : List W := mkIw 14176801613 5502959884 l149
lemma s149 : SubR 14176801613 7 :=
  eSub 14176801613 5502959884 8673841729 m149 g149 b149 7 l149 w149 (by decide +kernel) (ball_cons s75 (ball_cons s87 (ball_cons s93 ball_nil))) (by decide +kernel)
def l150 : List (ℕ × ℕ) := [(234939278,7),(15267323918,7),(15267324800,7)]
def g150 : ℕ := 0x20820
def b150 : ℕ := 0x20820
def m150 : ℕ := Nat.sub (Nat.shiftLeft 1 56) 1
def w150 : List W := mkIw 15267324814 4462772494 l150
lemma s150 : SubR 15267324814 7 :=
  eSub 15267324814 4462772494 10804552320 m150 g150 b150 7 l150 w150 (by decide +kernel) (ball_cons s54 (ball_cons s90 (ball_cons s94 ball_nil))) (by decide +kernel)
lemma s151 : SubR 16361717775 8 :=
  permSubRefuteBy [(2,26),(8,14),(8,33),(17,26),(5,26),(8,29),(11,13),(1,5),(8,25),(17,32),(2,31),(14,30),(13,24),(11,21),(5,20),(8,19),(7,18),(0,5),(2,15),(2,3),(1,27),(0,9)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s114
def l152 : List (ℕ × ℕ) := [(11814043659,6),(38168166435,6),(44711280681,6),(11998593024,6),(38177341440,6)]
def g152 : ℕ := 0x20820820
def b152 : ℕ := 0x21861861
def m152 : ℕ := Nat.sub (Nat.shiftLeft 1 63) 1
def w152 : List W := mkIw 46903590955 1778909194 l152
lemma s152 : SubR 46903590955 7 :=
  eSub 46903590955 1778909194 45124681761 m152 g152 b152 7 l152 w152 (by decide +kernel) (ball_cons s21 (ball_cons s27 (ball_cons s29 (ball_cons s33 (ball_cons s35 ball_nil))))) (by decide +kernel)
lemma s153 : SubR 49085153325 8 :=
  permSubRefuteBy [(17,29),(15,27),(14,26),(12,24),(11,23),(9,21),(8,20),(6,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s131
lemma s154 : SubR 16361718720 8 :=
  permSubRefuteBy [(31,35),(31,33),(14,15),(2,5),(0,2),(17,27),(15,26),(14,25),(12,24),(0,21),(0,11),(0,9),(5,20),(3,19),(2,18),(0,7)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s131
lemma s155 : SubR 16361779200 8 :=
  permSubRefuteBy [(33,35),(27,29),(2,5),(1,2),(0,1),(0,21),(0,17),(5,20),(2,19),(1,18),(0,15)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s142
lemma s156 : SubR 49085337600 7 :=
  permSubRefuteBy [(11,23),(9,21),(8,20),(6,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s147
def l157 : List (ℕ × ℕ) := [(11814088715,7),(11998638080,7),(11811205131,6),(11814043659,6)]
def g157 : ℕ := 0x820820
def b157 : ℕ := 0x861820
def m157 : ℕ := Nat.sub (Nat.shiftLeft 1 56) 1
def w157 : List W := mkIw 11998638091 1242071050 l157
abbrev f157 := fnN true 11998638091 1242071050 10756567041 m157 g157
abbrev r157 := rsN m157 g157 b157 7 w157
lemma c157 : chkN 11998638091 1242071050 10756567041 m157 g157 b157 7 l157 w157 = true := by decide +kernel
lemma q22: Q r157 (f157 7) := by decide +kernel
lemma s157 : SubR 11998638091 7 := pSub c157 (ball_cons s79 (ball_cons s100 (ball_cons s15 (ball_cons s21 ball_nil)))) q22
lemma s158 : SubR 14180208653 7 :=
  permSubRefuteBy [(9,21),(8,20),(6,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s149
lemma s159 : SubR 45812981802 7 :=
  permSubRefuteBy [(0,12),(0,35),(24,33),(12,14),(0,26),(0,2),(15,29),(14,31),(12,23),(5,13),(3,25),(2,21),(0,19)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s110
lemma s160 : SubR 7635497408 7 :=
  permSubRefuteBy [(2,14),(2,8),(5,14),(5,17),(2,11),(2,3),(8,15),(9,14),(17,32),(15,31),(0,14),(6,12),(11,30),(9,26),(1,8),(6,13),(6,7),(5,25),(3,24),(2,20),(1,19),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s103
def l161 : List (ℕ × ℕ) := [(771943342,9),(195567,8),(788721711,8),(251720655,8),(187245,7),(654313959,7),(754977645,7),(654471207,7),(234939264,6),(637692288,6)]
def g161 : ℕ := 0x820820820820820
def b161 : ℕ := 0x8e38a28a2861860
def m161 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w161 : List W := mkIw 788724719 704807182 l161
abbrev f161 := fnN true 788724719 704807182 83917537 m161 g161
abbrev r161 := rsN m161 g161 b161 9 w161
lemma c161 : chkN 788724719 704807182 83917537 m161 g161 b161 9 l161 w161 = true := by decide +kernel
lemma q23: Q (T r161 4) (f161 9) := by decide +kernel
lemma q24: Q (D r161 4) (f161 9) := by decide +kernel
lemma q25: Q r161 (f161 9) := qa 4 q23 q24
lemma s161 : SubR 788724719 9 := pSub c161 (ball_cons s114 (ball_cons s103 (ball_cons s110 (ball_cons s111 (ball_cons s38 (ball_cons s48 (ball_cons s49 (ball_cons s52 (ball_cons s9 (ball_cons s10 ball_nil)))))))))) q25
lemma s162 : SubR 1040445374 9 :=
  permSubRefuteBy [(24,28),(12,16),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s161
def l163 : List (ℕ × ℕ) := [(783813550,8),(800849967,8),(255591375,8),(654313959,7),(754977645,7),(664537536,7)]
def g163 : ℕ := 0x820820820
def b163 : ℕ := 0x861860820
def m163 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w163 : List W := mkIw 800852975 706216206 l163
lemma s163 : SubR 800852975 8 :=
  eSub 800852975 706216206 94636769 m163 g163 b163 8 l163 w163 (by decide +kernel) (ball_cons s119 (ball_cons s116 (ball_cons s118 (ball_cons s48 (ball_cons s49 (ball_cons s61 ball_nil)))))) (by decide +kernel)
lemma s164 : SubR 1056444350 8 :=
  permSubRefuteBy [(24,28),(18,22),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s163
def l165 : List (ℕ × ℕ) := [(783999022,9),(788721711,8),(800849967,8),(255651855,8),(732868651,8),(11448363,7),(11980845,7),(654471207,7),(766771245,7),(255651840,7),(664694784,7)]
def g165 : ℕ := 0x20820820820820820
def b165 : ℕ := 0x228a28a28a1861860
def m165 : ℕ := Nat.sub (Nat.shiftLeft 1 100) 1
def w165 : List W := mkIw 801042479 706379790 l165
abbrev f165 := fnN true 801042479 706379790 94662689 m165 g165
abbrev r165 := rsN m165 g165 b165 9 w165
lemma c165 : chkN 801042479 706379790 94662689 m165 g165 b165 9 l165 w165 = true := by decide +kernel
lemma q26: Q r165 (f165 9) := by decide +kernel
lemma s165 : SubR 801042479 9 := pSub c165 (ball_cons s123 (ball_cons s110 (ball_cons s116 (ball_cons s121 (ball_cons s122 (ball_cons s41 (ball_cons s42 (ball_cons s52 (ball_cons s57 (ball_cons s64 (ball_cons s65 ball_nil))))))))))) q26
lemma s166 : SubR 1056694334 9 :=
  permSubRefuteBy [(24,28),(18,22),(12,16),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s165
def l167 : List (ℕ × ℕ) := [(238609294,9),(238609280,8),(255591375,8),(255651855,8),(3994575,8),(251720655,8),(255591360,7),(255651840,7)]
def g167 : ℕ := 0x820820820820
def b167 : ℕ := 0x8a2861861860
def m167 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w167 : List W := mkIw 255652815 169378062 l167
abbrev f167 := fnN true 255652815 169378062 86274753 m167 g167
abbrev ex167 := expand_refute true 255652815 169378062 86274753 m167 g167
abbrev r167 := rsN m167 g167 b167 9 w167
lemma c167 : chkN 255652815 169378062 86274753 m167 g167 b167 9 l167 w167 = true := by decide +kernel
lemma q27: Q (T r167 5) (f167 9) := by decide +kernel
def q29: List St := E (D r167 5) true 255652815 m167 g167 8
lemma q30: Q (T q29 10) (f167 8) := by decide +kernel
lemma q31: Q (D q29 10) (f167 8) := by decide +kernel
lemma q32: Q q29 (f167 8) := qa 10 q30 q31
lemma q28: Q (D r167 5) (f167 9) := ex167 6 (D r167 5) (by decide +kernel) q32
lemma q33: Q r167 (f167 9) := qa 5 q27 q28
lemma s167 : SubR 255652815 9 := pSub c167 (ball_cons s127 (ball_cons s69 (ball_cons s118 (ball_cons s121 (ball_cons s107 (ball_cons s111 (ball_cons s59 (ball_cons s64 ball_nil)))))))) q33
lemma s168 : SubR 511305630 9 :=
  permSubRefuteBy [(24,28),(18,22),(12,16),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167
def l169 : List (ℕ × ℕ) := [(715827882,8),(732868651,8),(11448363,7)]
def g169 : ℕ := 0x20820
def b169 : ℕ := 0x21820
def m169 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w169 : List W := [⟨43,0xffffff,pn_0,0xffcffc,pn_1,0x0,0x0,0x0⟩,⟨2752,0x0,pn_2,0x0,pn_2,0x1040,0x0,0x1040⟩,⟨176128,0xffffff000000,pn_3,0xf3ff3f000000,pn_4,0x0,0x0,0x0⟩,⟨11272192,0xfff000000000000,pn_5,0x8ff000000000000,pn_6,0x0,0x0,0x0⟩,⟨721420288,pn_7,pn_8,pn_9,pn_10,0x1000,0x0,0x1000⟩,⟨17043521,0x0,pn_11,0x0,pn_11,0x1,0x0,0x1⟩,⟨34087042,pn_12,pn_13,pn_14,pn_15,0x0,0x0,0x0⟩,⟨136348168,pn_16,pn_17,pn_18,pn_19,0x0,0x0,0x0⟩,⟨545392672,pn_20,pn_21,pn_22,pn_23,0x0,0x0,0x0⟩]
abbrev f169 := fnN true 732871403 705331210 27540193 m169 g169
abbrev ex169 := expand_refute true 732871403 705331210 27540193 m169 g169
def r169 := cachedRoots w169 b169 [477]
lemma rc169 : r169 = rsN m169 g169 b169 8 w169 := by decide +kernel
lemma c169 : chkN 732871403 705331210 27540193 m169 g169 b169 8 l169 w169 = true := by decide +kernel
def q35: List St := E r169 true 732871403 m169 g169 7
lemma q36: Q (T q35 17) (f169 7) := by decide +kernel
lemma q37: Q (S q35 17 4) (f169 7) := by decide +kernel
lemma q38: Q (S q35 21 24) (f169 7) := by decide +kernel
lemma q39: Q (D q35 45) (f169 7) := by decide +kernel
lemma q40: Q q35 (f169 7) := qa 17 q36 (qb 17 4 q37 (qb 21 24 q38 q39))
lemma q34: Q r169 (f169 8) := ex169 5 r169 (by decide +kernel) q40
lemma s169 : SubR 732871403 8 := pSub c169 (ball_cons s128 (ball_cons s122 (ball_cons s41 ball_nil))) (rootChecked rc169 q34)
def l170 : List (ℕ × ℕ) := [(783999022,9),(771943342,9),(238609294,9),(12250030,9),(647653760,8)]
def g170 : ℕ := 0x20820820
def b170 : ℕ := 0x21820820
def m170 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w170 : List W := mkIw 784001966 706380046 l170
lemma s170 : SubR 784001966 9 :=
  eSub 784001966 706380046 77621920 m170 g170 b170 9 l170 w170 (by decide +kernel) (ball_cons s123 (ball_cons s114 (ball_cons s127 (ball_cons s109 (ball_cons s70 ball_nil))))) (by decide +kernel)
lemma s171 : SubR 988524218 8 :=
  permSubRefuteBy [(24,28),(18,22),(12,16),(6,10),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s169
def l172 : List (ℕ × ℕ) := [(48330362925,9),(49404370990,9),(46182346795,9)]
def g172 : ℕ := 0x20820
def b172 : ℕ := 0x20820
def m172 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w172 : List W := mkIw 50478379055 5370445838 l172
lemma s172 : SubR 50478379055 9 :=
  eSub 50478379055 5370445838 45107933217 m172 g172 b172 9 l172 w172 (by decide +kernel) (ball_cons s134 (ball_cons s135 (ball_cons s133 ball_nil))) (by decide +kernel)
def l173 : List (ℕ × ℕ) := [(41876093415,8),(41886316992,8),(41886314496,7),(10119552,6),(39728599077,6),(40802344998,6)]
def g173 : ℕ := 0x820820820
def b173 : ℕ := 0x8a28a1820
def m173 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w173 : List W := mkIw 41886317031 5370413318 l173
abbrev f173 := fnN true 41886317031 5370413318 36515903713 m173 g173
abbrev r173 := rsN m173 g173 b173 8 w173
lemma c173 : chkN 41886317031 5370413318 36515903713 m173 g173 b173 8 l173 w173 = true := by decide +kernel
lemma q41: Q r173 (f173 8) := by decide +kernel
lemma s173 : SubR 41886317031 8 := pSub c173 (ball_cons s130 (ball_cons s137 (ball_cons s78 (ball_cons s5 (ball_cons s16 (ball_cons s17 ball_nil)))))) q41
def l174 : List (ℕ × ℕ) := [(46892494891,8),(46171074603,7),(11811205131,6),(44023582761,6),(38168166435,6),(44711280681,6),(11995754496,6),(38168309760,6)]
def g174 : ℕ := 0x820820820820
def b174 : ℕ := 0x8a28a28a2860
def m174 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w174 : List W := mkIw 64340865083 1778548746 l174
abbrev f174 := fnN true 64340865083 1778548746 62562316337 m174 g174
abbrev r174 := rsN m174 g174 b174 8 w174
lemma c174 : chkN 64340865083 1778548746 62562316337 m174 g174 b174 8 l174 w174 = true := by decide +kernel
lemma q42: Q r174 (f174 8) := by decide +kernel
lemma s174 : SubR 64340865083 8 := pSub c174 (ball_cons s143 (ball_cons s72 (ball_cons s15 (ball_cons s18 (ball_cons s27 (ball_cons s29 (ball_cons s31 (ball_cons s32 ball_nil)))))))) q42
lemma s175 : SubR 67612434494 9 :=
  permSubRefuteBy [(9,11),(8,9),(7,8),(7,24),(24,35),(6,12),(12,34),(11,33),(9,32),(8,31),(7,28),(6,16),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s161
def l176 : List (ℕ × ℕ) := [(16357847055,9),(16357848000,8),(15267324814,8),(7633662407,8),(251720655,8),(7633633735,7),(14176748365,7),(234939264,6),(11811205131,6),(13958697792,6),(11995754496,6)]
def g176 : ℕ := 0x20820820820820820
def b176 : ℕ := 0x238e38e28a1861860
def m176 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w176 : List W := mkIw 16357848015 5536514318 l176
abbrev f176 := fnN true 16357848015 5536514318 10821333697 m176 g176
abbrev r176 := rsN m176 g176 b176 9 w176
lemma c176 : chkN 16357848015 5536514318 10821333697 m176 g176 b176 9 l176 w176 = true := by decide +kernel
lemma q43: Q r176 (f176 9) := by decide +kernel
lemma s176 : SubR 16357848015 9 := pSub c176 (ball_cons s140 (ball_cons s145 (ball_cons s150 (ball_cons s148 (ball_cons s111 (ball_cons s86 (ball_cons s87 (ball_cons s9 (ball_cons s15 (ball_cons s19 (ball_cons s31 ball_nil))))))))))) q43
def l177 : List (ℕ × ℕ) := [(15267324814,8),(503441310,8),(32715694110,8),(15267324800,7)]
def g177 : ℕ := 0x820820
def b177 : ℕ := 0x860820
def m177 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w177 : List W := mkIw 32715696030 4462772494 l177
abbrev f177 := fnN true 32715696030 4462772494 28252923536 m177 g177
abbrev r177 := rsN m177 g177 b177 8 w177
lemma c177 : chkN 32715696030 4462772494 28252923536 m177 g177 b177 8 l177 w177 = true := by decide +kernel
lemma q44: Q r177 (f177 8) := by decide +kernel
lemma s177 : SubR 32715696030 8 := pSub c177 (ball_cons s150 (ball_cons s112 (ball_cons s141 (ball_cons s94 ball_nil)))) q44
def l178 : List (ℕ × ℕ) := [(42530402343,9),(42530245095,9),(637692326,8)]
def g178 : ℕ := 0x20820
def b178 : ℕ := 0x21820
def m178 : ℕ := Nat.sub (Nat.shiftLeft 1 96) 1
def w178 : List W := mkIw 42530404839 5939265798 l178
lemma s178 : SubR 42530404839 9 :=
  eSub 42530404839 5939265798 36591139041 m178 g178 b178 9 l178 w178 (by decide +kernel) (ball_cons s142 (ball_cons s138 (ball_cons s55 ball_nil))) (by decide +kernel)
lemma s179 : SubR 46892497643 8 :=
  permSubRefuteBy [(24,33),(7,11),(15,29),(12,35),(11,16),(9,28),(4,7),(4,34),(5,13),(4,6),(3,25),(0,31)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s174
def l180 : List (ℕ × ℕ) := [(16361717775,9),(49085153325,9),(42530242599,8),(49073356845,8),(16361717760,8),(42540466176,8),(46903590955,8),(800849967,8),(16110059535,7),(783810606,7),(15270936590,7),(16357785615,7),(49085153280,7),(766771245,7),(749731884,6),(7633633287,6),(14176747533,6),(41439723558,6),(47982837804,6),(15270936576,6),(41449684992,6),(11814043659,6),(38168166435,6),(44711280681,6),(11998593024,6),(38177341440,6),(40358903808,6)]
def g180 : ℕ := 0x20820820820820820820820820820820820820820
def b180 : ℕ := 0x249249249249249249248e38e38e38a28a28a2861
def m180 : ℕ := Nat.sub (Nat.shiftLeft 1 100) 1
def w180 : List W := [⟨47,0x3fffffff,pn_24,0x3fcff3fc,pn_25,0x1041000001040000000001000000000041000000,0x0,0x1041000001040000000001000000000041000000⟩,⟨12320768,0x3ffffc0000000,pn_26,0x3e3f8c0000000,pn_27,0x41000001041040000040000000000041000,0x0,0x41000001041040000040000000000041000⟩,⟨788529152,pn_28,pn_29,pn_30,pn_31,0x40000000000000000001000000000000,0x0,0x40000000000000000001000000000000⟩,⟨50465865728,pn_32,pn_33,pn_34,pn_35,0x1040000040040000000000,0x0,0x1040000040040000000000⟩,⟨1090781185,pn_36,pn_37,pn_38,pn_39,0x1041040001000001040000000000000,0x0,0x1041040001000001040000000000000⟩,⟨2181562370,0xffc00ffc00003ff,pn_40,0xdfc00dfc000037f,pn_41,0x1000040000001001001041000000000000040040,0x0,0x1000040000001001001041000000000000040040⟩,⟨4363124740,pn_42,pn_43,pn_44,pn_45,0x41041040000000000000000000001000000000,0x0,0x41041040000000000000000000001000000000⟩,⟨8726249480,pn_46,pn_47,pn_48,pn_49,0x1040001001000040040000000000000040001000,0x0,0x1040001001000040040000000000000040001000⟩,⟨34904997920,pn_50,pn_51,pn_52,pn_53,0x1000040040001040000041001000001000001,0x0,0x1000040040001040000041001000001000001⟩]
abbrev f180 := fnN true 51266715695 6074925070 45191790625 m180 g180
abbrev ex180 := expand_refute true 51266715695 6074925070 45191790625 m180 g180
def r180 := cachedRoots w180 b180 [247,251,253,254,255,375,379,381,382,383,439,443,445,446,447,471,475,477,478,479,487,491,493,494,495,503,507,509,510,511]
lemma rc180 : r180 = rsN m180 g180 b180 10 w180 := by decide +kernel
lemma c180 : chkN 51266715695 6074925070 45191790625 m180 g180 b180 10 l180 w180 = true := by decide +kernel
lemma q45: Q (T r180 1) (f180 10) := by decide +kernel
lemma q46: Q (S r180 1 1) (f180 10) := by decide +kernel
def q48: List St := E (S r180 2 1) true 51266715695 m180 g180 9
lemma q49: Q (T q48 3) (f180 9) := by decide +kernel
lemma q50: Q (S q48 3 2) (f180 9) := by decide +kernel
def q52: List St := E (S q48 5 1) true 51266715695 m180 g180 8
lemma q53: Q (T q52 5) (f180 8) := by decide +kernel
lemma q54: Q (S q52 5 13) (f180 8) := by decide +kernel
lemma q55: Q (D q52 18) (f180 8) := by decide +kernel
lemma q56: Q q52 (f180 8) := qa 5 q53 (qb 5 13 q54 q55)
lemma q51: Q (S q48 5 1) (f180 9) := ex180 6 (S q48 5 1) (by decide +kernel) q56
lemma q57: Q (S q48 6 12) (f180 9) := by decide +kernel
lemma q58: Q (D q48 18) (f180 9) := by decide +kernel
lemma q59: Q q48 (f180 9) := qa 3 q49 (qb 3 2 q50 (qb 5 1 q51 (qb 6 12 q57 q58)))
lemma q47: Q (S r180 2 1) (f180 10) := ex180 7 (S r180 2 1) (by decide +kernel) q59
def q61: List St := E (S r180 3 1) true 51266715695 m180 g180 9
lemma q62: Q (T q61 4) (f180 9) := by decide +kernel
lemma q63: Q (S q61 4 14) (f180 9) := by decide +kernel
lemma q64: Q (D q61 18) (f180 9) := by decide +kernel
lemma q65: Q q61 (f180 9) := qa 4 q62 (qb 4 14 q63 q64)
lemma q60: Q (S r180 3 1) (f180 10) := ex180 7 (S r180 3 1) (by decide +kernel) q65
def q67: List St := E (S r180 4 1) true 51266715695 m180 g180 9
lemma q68: Q (T q67 31) (f180 9) := by decide +kernel
lemma q69: Q (D q67 31) (f180 9) := by decide +kernel
lemma q70: Q q67 (f180 9) := qa 31 q68 q69
lemma q66: Q (S r180 4 1) (f180 10) := ex180 7 (S r180 4 1) (by decide +kernel) q70
lemma q71: Q (S r180 5 1) (f180 10) := by decide +kernel
lemma q72: Q (S r180 6 1) (f180 10) := by decide +kernel
def q74: List St := E (S r180 7 1) true 51266715695 m180 g180 9
lemma q75: Q (T q74 4) (f180 9) := by decide +kernel
lemma q76: Q (S q74 4 9) (f180 9) := by decide +kernel
lemma q77: Q (D q74 13) (f180 9) := by decide +kernel
lemma q78: Q q74 (f180 9) := qa 4 q75 (qb 4 9 q76 q77)
lemma q73: Q (S r180 7 1) (f180 10) := ex180 7 (S r180 7 1) (by decide +kernel) q78
def q80: List St := E (S r180 8 1) true 51266715695 m180 g180 9
lemma q81: Q (T q80 9) (f180 9) := by decide +kernel
lemma q82: Q (S q80 9 5) (f180 9) := by decide +kernel
lemma q83: Q (D q80 14) (f180 9) := by decide +kernel
lemma q84: Q q80 (f180 9) := qa 9 q81 (qb 9 5 q82 q83)
lemma q79: Q (S r180 8 1) (f180 10) := ex180 7 (S r180 8 1) (by decide +kernel) q84
lemma q85: Q (S r180 9 1) (f180 10) := by decide +kernel
lemma q86: Q (S r180 10 4) (f180 10) := by decide +kernel
lemma q87: Q (S r180 14 2) (f180 10) := by decide +kernel
lemma q88: Q (S r180 16 1) (f180 10) := by decide +kernel
def q90: List St := E (S r180 17 1) true 51266715695 m180 g180 9
lemma q91: Q (T q90 8) (f180 9) := by decide +kernel
lemma q92: Q (S q90 8 13) (f180 9) := by decide +kernel
lemma q93: Q (D q90 21) (f180 9) := by decide +kernel
lemma q94: Q q90 (f180 9) := qa 8 q91 (qb 8 13 q92 q93)
lemma q89: Q (S r180 17 1) (f180 10) := ex180 7 (S r180 17 1) (by decide +kernel) q94
def q96: List St := E (S r180 18 1) true 51266715695 m180 g180 9
lemma q97: Q (T q96 5) (f180 9) := by decide +kernel
def q99: List St := E (S q96 5 1) true 51266715695 m180 g180 8
lemma q100: Q (T q99 6) (f180 8) := by decide +kernel
lemma q101: Q (S q99 6 12) (f180 8) := by decide +kernel
lemma q102: Q (D q99 18) (f180 8) := by decide +kernel
lemma q103: Q q99 (f180 8) := qa 6 q100 (qb 6 12 q101 q102)
lemma q98: Q (S q96 5 1) (f180 9) := ex180 6 (S q96 5 1) (by decide +kernel) q103
lemma q104: Q (S q96 6 14) (f180 9) := by decide +kernel
lemma q105: Q (D q96 20) (f180 9) := by decide +kernel
lemma q106: Q q96 (f180 9) := qa 5 q97 (qb 5 1 q98 (qb 6 14 q104 q105))
lemma q95: Q (S r180 18 1) (f180 10) := ex180 7 (S r180 18 1) (by decide +kernel) q106
lemma q107: Q (S r180 19 1) (f180 10) := by decide +kernel
lemma q108: Q (S r180 20 4) (f180 10) := by decide +kernel
lemma q109: Q (S r180 24 3) (f180 10) := by decide +kernel
def q111: List St := E (S r180 27 1) true 51266715695 m180 g180 9
lemma q112: Q (T q111 14) (f180 9) := by decide +kernel
lemma q113: Q (D q111 14) (f180 9) := by decide +kernel
lemma q114: Q q111 (f180 9) := qa 14 q112 q113
lemma q110: Q (S r180 27 1) (f180 10) := ex180 7 (S r180 27 1) (by decide +kernel) q114
def q116: List St := E (S r180 28 1) true 51266715695 m180 g180 9
lemma q117: Q (T q116 24) (f180 9) := by decide +kernel
lemma q118: Q (D q116 24) (f180 9) := by decide +kernel
lemma q119: Q q116 (f180 9) := qa 24 q117 q118
lemma q115: Q (S r180 28 1) (f180 10) := ex180 7 (S r180 28 1) (by decide +kernel) q119
def q121: List St := E (D r180 29) true 51266715695 m180 g180 9
lemma q122: Q (T q121 16) (f180 9) := by decide +kernel
lemma q123: Q (S q121 16 7) (f180 9) := by decide +kernel
lemma q124: Q (S q121 23 18) (f180 9) := by decide +kernel
lemma q125: Q (D q121 41) (f180 9) := by decide +kernel
lemma q126: Q q121 (f180 9) := qa 16 q122 (qb 16 7 q123 (qb 23 18 q124 q125))
lemma q120: Q (D r180 29) (f180 10) := ex180 7 (D r180 29) (by decide +kernel) q126
lemma q127: Q r180 (f180 10) := qa 1 q45 (qb 1 1 q46 (qb 2 1 q47 (qb 3 1 q60 (qb 4 1 q66 (qb 5 1 q71 (qb 6 1 q72 (qb 7 1 q73 (qb 8 1 q79 (qb 9 1 q85 (qb 10 4 q86 (qb 14 2 q87 (qb 16 1 q88 (qb 17 1 q89 (qb 18 1 q95 (qb 19 1 q107 (qb 20 4 q108 (qb 24 3 q109 (qb 27 1 q110 (qb 28 1 q115 q120)))))))))))))))))))
lemma s180 : SubR 51266715695 10 := pSub c180 (ball_cons s151 (ball_cons s153 (ball_cons s82 (ball_cons s83 (ball_cons s96 (ball_cons s97 (ball_cons s152 (ball_cons s116 (ball_cons s76 (ball_cons s58 (ball_cons s99 (ball_cons s81 (ball_cons s98 (ball_cons s57 (ball_cons s11 (ball_cons s25 (ball_cons s26 (ball_cons s28 (ball_cons s30 (ball_cons s34 (ball_cons s37 (ball_cons s21 (ball_cons s27 (ball_cons s29 (ball_cons s33 (ball_cons s35 (ball_cons s36 ball_nil))))))))))))))))))))))))))) (rootChecked rc180 q127)
def l181 : List (ℕ × ℕ) := [(46903590955,8),(11814043659,6),(38168166435,6),(44711280681,6),(11998593024,6),(38177341440,6)]
def g181 : ℕ := 0x820820820
def b181 : ℕ := 0x8a28a28a0
def m181 : ℕ := Nat.sub (Nat.shiftLeft 1 91) 1
def w181 : List W := mkIw 64356089915 1778909194 l181
abbrev f181 := fnN true 64356089915 1778909194 62577180721 m181 g181
abbrev r181 := rsN m181 g181 b181 8 w181
lemma c181 : chkN 64356089915 1778909194 62577180721 m181 g181 b181 8 l181 w181 = true := by decide +kernel
lemma q128: Q r181 (f181 8) := by decide +kernel
lemma s181 : SubR 64356089915 8 := pSub c181 (ball_cons s152 (ball_cons s21 (ball_cons s27 (ball_cons s29 (ball_cons s33 (ball_cons s35 ball_nil)))))) q128
lemma s182 : SubR 67628433470 8 :=
  permSubRefuteBy [(9,11),(8,9),(7,8),(7,24),(24,35),(6,18),(18,34),(11,33),(9,32),(8,31),(7,28),(6,22),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s163
lemma s183 : SubR 46903593707 8 :=
  permSubRefuteBy [(9,11),(24,31),(7,11),(19,29),(18,35),(11,22),(4,9),(7,28),(4,34),(5,21),(4,6),(1,27),(0,33)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s181
lemma s184 : SubR 32723558430 9 :=
  permSubRefuteBy [(12,14),(12,15),(13,14),(15,18),(13,34),(13,24),(21,26),(20,27),(19,25),(18,33),(8,15),(9,14),(7,13),(12,32),(9,31),(8,28),(7,22),(6,16),(2,3),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s167
def l185 : List (ℕ × ℕ) := [(46182346795,9),(11998638091,8),(45812981802,8),(732868651,8),(38168309795,7),(11998638080,7),(38177484800,7),(715825194,7),(38168166435,6),(44711280681,6),(11995754496,6),(11998593024,6)]
def g185 : ℕ := 0x820820820820820820
def b185 : ℕ := 0x8e38e38a28a2861860
def m185 : ℕ := Nat.sub (Nat.shiftLeft 1 99) 1
def w185 : List W := mkIw 46903767083 1779073034 l185
abbrev f185 := fnN true 46903767083 1779073034 45124694049 m185 g185
abbrev r185 := rsN m185 g185 b185 9 w185
lemma c185 : chkN 46903767083 1779073034 45124694049 m185 g185 b185 9 l185 w185 = true := by decide +kernel
lemma q129: Q r185 (f185 9) := by decide +kernel
lemma s185 : SubR 46903767083 9 := pSub c185 (ball_cons s133 (ball_cons s157 (ball_cons s159 (ball_cons s122 (ball_cons s91 (ball_cons s100 (ball_cons s102 (ball_cons s68 (ball_cons s27 (ball_cons s29 (ball_cons s31 (ball_cons s33 ball_nil)))))))))))) q129
lemma s186 : SubR 63265546298 8 :=
  permSubRefuteBy [(6,11),(6,9),(7,11),(9,24),(24,35),(7,18),(18,34),(6,12),(12,33),(11,31),(9,28),(7,22),(6,16),(0,4)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s169
lemma s187 : SubR 42540628416 9 :=
  permSubRefuteBy [(5,23),(2,20),(1,19),(0,18)] (by decide +kernel) (by decide +kernel) (by decide +kernel) s178
def l188 : List (ℕ × ℕ) := [(801042479,10),(784001966,10),(788724719,10),(255652815,10)]
def g188 : ℕ := 0x820820
def b188 : ℕ := 0x820820
def m188 : ℕ := Nat.sub (Nat.shiftLeft 1 154) 1
def w188 : List W := mkIw 801045487 706380046 l188
lemma s188 : SubR 801045487 10 :=
  eSub 801045487 706380046 94665441 m188 g188 b188 10 l188 w188 (by decide +kernel) (ball_cons s165 (ball_cons s170 (ball_cons s161 (ball_cons s167 ball_nil)))) (by decide +kernel)
def l189 : List (ℕ × ℕ) := [(50478379055,10),(48318569325,9),(12250030,9)]
def g189 : ℕ := 0x20820
def b189 : ℕ := 0x21860
def m189 : ℕ := Nat.sub (Nat.shiftLeft 1 150) 1
def w189 : List W := mkIw 50478382063 5370446094 l189
lemma s189 : SubR 50478382063 10 :=
  eSub 50478382063 5370446094 45107935969 m189 g189 b189 10 l189 w189 (by decide +kernel) (ball_cons s172 (ball_cons s131 (ball_cons s109 ball_nil))) (by decide +kernel)
def l190 : List (ℕ × ℕ) := [(46903767083,10),(46182346795,9),(64340865083,9),(64356089915,9),(63265546298,9),(11998638091,8),(988520506,8),(11814088715,7),(38168309795,7),(11998638080,7),(38177484800,7),(15441978,7),(11811205131,6),(44023582761,6),(38168166435,6),(44711280681,6),(11995754496,6),(38168309760,6),(11998593024,6)]
def g190 : ℕ := 0x20820820820820820820820820820
def b190 : ℕ := 0x249249249248e38e38e28a1861860
def m190 : ℕ := Nat.sub (Nat.shiftLeft 1 144) 1
def w190 : List W := [⟨59,0xffffffff,pn_54,0xfff8fff8,pn_55,0x1041000000001040000000000000,0x0,0x1041000000001040000000000000⟩,⟨241664,pn_56,pn_57,pn_58,pn_59,0x1000041000000000000000040000,0x0,0x1000041000000000000000040000⟩,⟨15466496,pn_60,pn_61,pn_62,pn_63,0x41041041000001000000001000,0x0,0x41041041000001000000001000⟩,⟨989855744,pn_64,pn_65,pn_66,pn_67,0x41040000040000000040,0x0,0x41040000040000000040⟩,⟨63350767616,pn_68,pn_69,pn_70,pn_71,0x40000001000000000,0x0,0x40000001000000000⟩,⟨1090785281,pn_68,pn_72,pn_73,pn_74,0x40000001001000000,0x0,0x40000001001000000⟩,⟨2181570562,pn_75,pn_76,pn_77,pn_78,0x40040000000000000000000,0x0,0x40040000000000000000000⟩,⟨8726282248,pn_79,pn_80,pn_81,pn_82,0x40001000001001000000000000,0x0,0x40001000001001000000000000⟩,⟨17452564496,0x0,pn_83,0x0,pn_83,0x1041041041001041040040000041,0x0,0x1041041041001041040040000041⟩,⟨34905128992,pn_84,pn_85,pn_86,pn_87,0x1001000001000040040040000000,0x0,0x1001000001000040040040000000⟩]
abbrev f190 := fnN true 64356331579 1779073034 62577258545 m190 g190
abbrev ex190 := expand_refute true 64356331579 1779073034 62577258545 m190 g190
def r190 := cachedRoots w190 b190 [751,759,763,765,766,767]
lemma rc190 : r190 = rsN m190 g190 b190 10 w190 := by decide +kernel
lemma c190 : chkN 64356331579 1779073034 62577258545 m190 g190 b190 10 l190 w190 = true := by decide +kernel
lemma q130: Q (T r190 2) (f190 10) := by decide +kernel
lemma q131: Q (S r190 2 1) (f190 10) := by decide +kernel
lemma q132: Q (S r190 3 2) (f190 10) := by decide +kernel
def q134: List St := E (D r190 5) true 64356331579 m190 g190 9
lemma q135: Q (T q134 3) (f190 9) := by decide +kernel
lemma q136: Q (S q134 3 12) (f190 9) := by decide +kernel
lemma q137: Q (S q134 15 12) (f190 9) := by decide +kernel
lemma q138: Q (D q134 27) (f190 9) := by decide +kernel
lemma q139: Q q134 (f190 9) := qa 3 q135 (qb 3 12 q136 (qb 15 12 q137 q138))
lemma q133: Q (D r190 5) (f190 10) := ex190 7 (D r190 5) (by decide +kernel) q139
lemma q140: Q r190 (f190 10) := qa 2 q130 (qb 2 1 q131 (qb 3 2 q132 q133))
lemma s190 : SubR 64356331579 10 := pSub c190 (ball_cons s185 (ball_cons s133 (ball_cons s174 (ball_cons s181 (ball_cons s186 (ball_cons s157 (ball_cons s125 (ball_cons s79 (ball_cons s91 (ball_cons s100 (ball_cons s102 (ball_cons s44 (ball_cons s15 (ball_cons s18 (ball_cons s27 (ball_cons s29 (ball_cons s31 (ball_cons s32 (ball_cons s33 ball_nil))))))))))))))))))) (rootChecked rc190 q140)
def l191 : List (ℕ × ℕ) := [(46903767083,10),(46182346795,9),(46892497643,9),(46903593707,9),(732871403,9),(11814088715,7),(38168309795,7),(11998638080,7),(38177484800,7),(11184810,7),(11811205131,6),(44023582761,6),(44711280681,6),(11995754496,6),(38168309760,6),(11998593024,6),(38177341440,6)]
def g191 : ℕ := 0x20820820820820820820820820
def b191 : ℕ := 0x249249249248e38e38e1861860
def m191 : ℕ := Nat.sub (Nat.shiftLeft 1 135) 1
def w191 : List W := [⟨43,0x3fffffff,pn_88,0x3ffe7ffc,pn_89,0x1041040000001040000000000,0x0,0x1041040000001040000000000⟩,⟨2752,0x0,pn_90,0x0,pn_90,0x1041041041001041040000041,0x0,0x1041041041001041040000041⟩,⟨176128,0xfffffffc0000000,pn_91,0xfe7ffcfc0000000,pn_92,0x1040001000000000000040000,0x0,0x1040001000000000000040000⟩,⟨11272192,pn_93,pn_94,pn_95,pn_96,0x1041041000001000001000,0x0,0x1041041000001000001000⟩,⟨721420288,pn_97,pn_98,pn_99,pn_100,0x41040000040000040,0x0,0x41040000040000040⟩,⟨46170898432,pn_101,pn_102,pn_103,pn_104,0x40000001000000,0x0,0x40000001000000⟩,⟨1090785345,pn_101,pn_105,pn_106,pn_107,0x40000000000000,0x0,0x40000000000000⟩,⟨2181570690,pn_108,pn_109,pn_110,pn_111,0x1040000000000000000,0x0,0x1040000000000000000⟩,⟨8726282760,pn_112,pn_113,pn_114,pn_115,0x1001000000001001000000000,0x0,0x1001000000001001000000000⟩,⟨34905131040,pn_116,pn_117,pn_118,pn_119,0x40040001000040040000000,0x0,0x40040001000040040000000⟩]
abbrev f191 := fnN true 46903769835 1779073034 45124696801 m191 g191
abbrev ex191 := expand_refute true 46903769835 1779073034 45124696801 m191 g191
def r191 := cachedRoots w191 b191 [509,765,893,957,1021]
lemma rc191 : r191 = rsN m191 g191 b191 10 w191 := by decide +kernel
lemma c191 : chkN 46903769835 1779073034 45124696801 m191 g191 b191 10 l191 w191 = true := by decide +kernel
lemma q141: Q (T r191 3) (f191 10) := by decide +kernel
lemma q142: Q (S r191 3 1) (f191 10) := by decide +kernel
def q144: List St := E (D r191 4) true 46903769835 m191 g191 9
lemma q145: Q (T q144 3) (f191 9) := by decide +kernel
lemma q146: Q (S q144 3 10) (f191 9) := by decide +kernel
lemma q147: Q (S q144 13 8) (f191 9) := by decide +kernel
lemma q148: Q (D q144 21) (f191 9) := by decide +kernel
lemma q149: Q q144 (f191 9) := qa 3 q145 (qb 3 10 q146 (qb 13 8 q147 q148))
lemma q143: Q (D r191 4) (f191 10) := ex191 7 (D r191 4) (by decide +kernel) q149
lemma q150: Q r191 (f191 10) := qa 3 q141 (qb 3 1 q142 q143)
lemma s191 : SubR 46903769835 10 := pSub c191 (ball_cons s185 (ball_cons s133 (ball_cons s179 (ball_cons s183 (ball_cons s169 (ball_cons s79 (ball_cons s91 (ball_cons s100 (ball_cons s102 (ball_cons s47 (ball_cons s15 (ball_cons s18 (ball_cons s29 (ball_cons s31 (ball_cons s32 (ball_cons s33 (ball_cons s35 ball_nil))))))))))))))))) (rootChecked rc191 q150)
def l192 : List (ℕ × ℕ) := [(50478382063,11),(48330362925,9),(46182346795,9),(48318566445,8),(41886317031,9),(41876093415,8),(16110121920,8),(41886316992,8),(257982,8),(33286123551,8),(16506942,8),(7989150,8),(32220241950,8),(16110120960,7),(41886314496,7),(16110059535,7),(249660,7),(11448363,7),(15441978,7),(158118,6),(3728256,6),(10119552,6),(11811205131,6),(39728599077,6),(40802344998,6),(44023582761,6),(13958697792,6),(39728601408,6),(11814043659,6),(15036112896,6),(39738298368,6),(40812306432,6)]
def g192 : ℕ := 0x820820820820820820820820820820820820820820820820
def b192 : ℕ := 0x9659659659659659659649249249238e38e38e38e28e28a0
def m192 : ℕ := Nat.sub (Nat.shiftLeft 1 200) 1
def w192 : List W := [⟨63,0xfffffffffffffff,pn_120,0xffff8ffff8ffff8,pn_121,0x41040041000000041000000001040000000041000000000,0x0,0x41040041000000041000000001040000000041000000000⟩,⟨4032,pn_122,pn_123,pn_124,pn_125,0x41041000041041000001040041041001040000000041040,0x0,0x41041000041041000001040041041001040000000041040⟩,⟨258048,pn_126,pn_127,pn_128,pn_129,0x1000000000000000000040000000000000000000000,0x0,0x1000000000000000000040000000000000000000000⟩,⟨16515072,pn_130,pn_131,pn_132,pn_133,0x41041041000040001000000000041000040040000,0x0,0x41041041000040001000000000041000040040000⟩,⟨67645734912,pn_134,pn_135,pn_136,pn_137,0x41041041000000041001000000000000,0x0,0x41041041000000041001000000000000⟩,⟨1074008129,pn_138,pn_139,pn_140,pn_141,0x40040000001000041041001000001041001000000000000,0x0,0x40040000001000041041001000001041001000000000000⟩,⟨2148016258,pn_142,pn_143,pn_144,pn_145,0x1000041040040000000001000000000000000000040040,0x0,0x1000041040040000000001000000000000000000040040⟩,⟨4296032516,pn_146,pn_147,pn_148,pn_149,0x1000040001000001040000000000000000000001000,0x0,0x1000040001000001040000000000000000000001000⟩,⟨8592065032,pn_150,pn_151,pn_152,pn_153,0x41000040001040040040000001000000000040041000000,0x0,0x41000040001040040040000001000000000040041000000⟩,⟨17184130064,0x0,pn_154,0x0,pn_154,0x41041041041041041040040041040000000041041041041,0x0,0x41041041041041041040040041040000000041041041041⟩,⟨34368260128,pn_155,pn_156,pn_157,pn_158,0x41001000001001000000040041040040001000000000,0x0,0x41001000001001000000040041040040001000000000⟩]
abbrev f192 := fnN true 67662512127 5370446094 62292066033 m192 g192
abbrev ex192 := expand_refute true 67662512127 5370446094 62292066033 m192 g192
def r192 := cachedRoots w192 b192 [1519,1527,1531,1533,1534,1535]
lemma rc192 : r192 = rsN m192 g192 b192 11 w192 := by decide +kernel
lemma c192 : chkN 67662512127 5370446094 62292066033 m192 g192 b192 11 l192 w192 = true := by decide +kernel
lemma q151: Q (T r192 1) (f192 11) := by decide +kernel
lemma q152: Q (S r192 1 2) (f192 11) := by decide +kernel
def q154: List St := E (S r192 3 1) true 67662512127 m192 g192 10
lemma q155: Q (T q154 3) (f192 10) := by decide +kernel
lemma q156: Q (S q154 3 2) (f192 10) := by decide +kernel
lemma q157: Q (S q154 5 1) (f192 10) := by decide +kernel
lemma q158: Q (S q154 6 6) (f192 10) := by decide +kernel
def q160: List St := E (S q154 12 1) true 67662512127 m192 g192 9
lemma q161: Q (T q160 22) (f192 9) := by decide +kernel
lemma q162: Q (D q160 22) (f192 9) := by decide +kernel
lemma q163: Q q160 (f192 9) := qa 22 q161 q162
lemma q159: Q (S q154 12 1) (f192 10) := ex192 7 (S q154 12 1) (by decide +kernel) q163
lemma q164: Q (S q154 13 1) (f192 10) := by decide +kernel
def q166: List St := E (S q154 14 1) true 67662512127 m192 g192 9
lemma q167: Q (T q166 11) (f192 9) := by decide +kernel
lemma q168: Q (D q166 11) (f192 9) := by decide +kernel
lemma q169: Q q166 (f192 9) := qa 11 q167 q168
lemma q165: Q (S q154 14 1) (f192 10) := ex192 7 (S q154 14 1) (by decide +kernel) q169
lemma q170: Q (S q154 15 3) (f192 10) := by decide +kernel
lemma q171: Q (S q154 18 6) (f192 10) := by decide +kernel
def q173: List St := E (S q154 24 1) true 67662512127 m192 g192 9
lemma q174: Q (T q173 2) (f192 9) := by decide +kernel
lemma q175: Q (S q173 2 6) (f192 9) := by decide +kernel
def q177: List St := E (S q173 8 1) true 67662512127 m192 g192 8
lemma q178: Q (T q177 2) (f192 8) := by decide +kernel
lemma q179: Q (S q177 2 3) (f192 8) := by decide +kernel
lemma q180: Q (S q177 5 5) (f192 8) := by decide +kernel
lemma q181: Q (D q177 10) (f192 8) := by decide +kernel
lemma q182: Q q177 (f192 8) := qa 2 q178 (qb 2 3 q179 (qb 5 5 q180 q181))
lemma q176: Q (S q173 8 1) (f192 9) := ex192 6 (S q173 8 1) (by decide +kernel) q182
lemma q183: Q (S q173 9 1) (f192 9) := by decide +kernel
lemma q184: Q (D q173 10) (f192 9) := by decide +kernel
lemma q185: Q q173 (f192 9) := qa 2 q174 (qb 2 6 q175 (qb 8 1 q176 (qb 9 1 q183 q184)))
lemma q172: Q (S q154 24 1) (f192 10) := ex192 7 (S q154 24 1) (by decide +kernel) q185
lemma q186: Q (D q154 25) (f192 10) := by decide +kernel
lemma q187: Q q154 (f192 10) := qa 3 q155 (qb 3 2 q156 (qb 5 1 q157 (qb 6 6 q158 (qb 12 1 q159 (qb 13 1 q164 (qb 14 1 q165 (qb 15 3 q170 (qb 18 6 q171 (qb 24 1 q172 q186)))))))))
lemma q153: Q (S r192 3 1) (f192 11) := ex192 8 (S r192 3 1) (by decide +kernel) q187
lemma q188: Q (S r192 4 1) (f192 11) := by decide +kernel
def q190: List St := E (D r192 5) true 67662512127 m192 g192 10
lemma q191: Q (T q190 1) (f192 10) := by decide +kernel
lemma q192: Q (S q190 1 2) (f192 10) := by decide +kernel
lemma q193: Q (S q190 3 5) (f192 10) := by decide +kernel
lemma q194: Q (S q190 8 5) (f192 10) := by decide +kernel
lemma q195: Q (S q190 13 2) (f192 10) := by decide +kernel
lemma q196: Q (S q190 15 2) (f192 10) := by decide +kernel
lemma q197: Q (S q190 17 1) (f192 10) := by decide +kernel
lemma q198: Q (D q190 18) (f192 10) := by decide +kernel
lemma q199: Q q190 (f192 10) := qa 1 q191 (qb 1 2 q192 (qb 3 5 q193 (qb 8 5 q194 (qb 13 2 q195 (qb 15 2 q196 (qb 17 1 q197 q198))))))
lemma q189: Q (D r192 5) (f192 11) := ex192 8 (D r192 5) (by decide +kernel) q199
lemma q200: Q r192 (f192 11) := qa 1 q151 (qb 1 2 q152 (qb 3 1 q153 (qb 4 1 q188 q189)))
lemma s192 : SubR 67662512127 11 := pSub c192 (ball_cons s189 (ball_cons s134 (ball_cons s133 (ball_cons s73 (ball_cons s173 (ball_cons s130 (ball_cons s136 (ball_cons s137 (ball_cons s104 (ball_cons s129 (ball_cons s106 (ball_cons s108 (ball_cons s132 (ball_cons s77 (ball_cons s78 (ball_cons s76 (ball_cons s40 (ball_cons s41 (ball_cons s44 (ball_cons s0 (ball_cons s4 (ball_cons s5 (ball_cons s15 (ball_cons s16 (ball_cons s17 (ball_cons s18 (ball_cons s19 (ball_cons s20 (ball_cons s21 (ball_cons s22 (ball_cons s23 (ball_cons s24 ball_nil)))))))))))))))))))))))))))))))) (rootChecked rc192 q200)
def l193 : List (ℕ × ℕ) := [(51266715695,11),(42530245095,9),(49073359725,9),(16361718720,9),(1056444350,9),(46903593707,9),(16110059535,7),(7633633735,7),(14176748365,7),(16357786560,7),(905973174,7),(1006636860,7),(511182720,7),(920128896,7),(11814043659,6),(38168166435,6)]
def g193 : ℕ := 0x820820820820820820820820
def b193 : ℕ := 0x9659249249249248a28a28a0
def m193 : ℕ := Nat.sub (Nat.shiftLeft 1 209) 1
def w193 : List W := [⟨63,0x1ffffffffffffff,pn_159,0x1fffe3fffc7fff8,pn_160,0x41000040000000040000,0x0,0x41000040000000040000⟩,⟨4032,pn_161,pn_162,pn_163,pn_164,0x41000000000001000000001,0x0,0x41000000000001000000001⟩,⟨16515072,pn_165,pn_166,pn_167,pn_168,0x40000041041040000001040,0x0,0x40000041041040000001040⟩,⟨1056964608,pn_169,pn_170,pn_171,pn_172,0x1000000000001000000000,0x0,0x1000000000001000000000⟩,⟨67645734912,pn_173,pn_174,pn_175,pn_176,0x41041000000001000000,0x0,0x41041000000001000000⟩,⟨1090781249,pn_177,pn_178,pn_179,pn_180,0x41041000000001000000,0x0,0x41041000000001000000⟩,⟨2181562498,pn_181,pn_182,pn_183,pn_184,0x40001000000001000,0x0,0x40001000000001000⟩,⟨4363124996,pn_185,pn_186,pn_187,pn_188,0x41000000000000040000000,0x0,0x41000000000000040000000⟩,⟨8726249992,pn_189,pn_190,pn_191,pn_192,0x40040001000040000000040,0x0,0x40040001000040000000040⟩,⟨17452499984,0x0,pn_193,0x0,pn_193,0x41000000041041040041041,0x0,0x41000000041041040041041⟩,⟨34904999968,pn_194,pn_195,pn_196,pn_197,0x1001000041041000040000,0x0,0x1001000041041000040000⟩]
abbrev f193 := fnN true 68719218687 6074925326 62644293361 m193 g193
abbrev ex193 := expand_refute true 68719218687 6074925326 62644293361 m193 g193
def r193 := cachedRoots w193 b193 [1533]
lemma rc193 : r193 = rsN m193 g193 b193 11 w193 := by decide +kernel
lemma c193 : chkN 68719218687 6074925326 62644293361 m193 g193 b193 11 l193 w193 = true := by decide +kernel
def q202: List St := E r193 true 68719218687 m193 g193 10
lemma q203: Q (T q202 10) (f193 10) := by decide +kernel
lemma q204: Q (S q202 10 1) (f193 10) := by decide +kernel
lemma q205: Q (S q202 11 3) (f193 10) := by decide +kernel
def q207: List St := E (S q202 14 1) true 68719218687 m193 g193 9
lemma q208: Q (T q207 4) (f193 9) := by decide +kernel
lemma q209: Q (D q207 4) (f193 9) := by decide +kernel
lemma q210: Q q207 (f193 9) := qa 4 q208 q209
lemma q206: Q (S q202 14 1) (f193 10) := ex193 7 (S q202 14 1) (by decide +kernel) q210
lemma q211: Q (D q202 15) (f193 10) := by decide +kernel
lemma q212: Q q202 (f193 10) := qa 10 q203 (qb 10 1 q204 (qb 11 3 q205 (qb 14 1 q206 q211)))
lemma q201: Q r193 (f193 11) := ex193 8 r193 (by decide +kernel) q212
lemma s193 : SubR 68719218687 11 := pSub c193 (ball_cons s180 (ball_cons s138 (ball_cons s139 (ball_cons s154 (ball_cons s164 (ball_cons s183 (ball_cons s76 (ball_cons s86 (ball_cons s87 (ball_cons s84 (ball_cons s50 (ball_cons s51 (ball_cons s60 (ball_cons s62 (ball_cons s21 (ball_cons s27 ball_nil)))))))))))))))) (rootChecked rc193 q201)
def l194 : List (ℕ × ℕ) := [(51266715695,11),(67662512127,12),(68719218687,12),(64356331579,11),(1056694334,10),(16357848015,10),(1040445374,10),(67612434494,10),(511305630,10),(32723558430,10),(16361779200,9),(48330362925,9),(42530245095,9),(49073359725,9),(49085153325,9),(16361718720,9),(46182346795,9),(637692326,8),(238609280,8),(647653760,8),(42530242599,8),(41439879206,8),(16361717760,8),(42540466176,8),(15270993920,8),(1056444350,9),(67628433470,9),(41886317031,9),(32715696030,9),(64356089915,9),(988524218,9),(41876093415,8),(16110121920,8),(41886316992,8),(16357848000,8),(42530404800,8),(14176801613,8),(14180208653,8),(257982,8),(33286123551,8),(7633662407,8),(7635497408,8),(1056440382,8),(16506942,8),(1056694272,8),(1006882620,8),(920346678,8),(1022607420,8),(65431388220,8),(49073544000,8),(49085337600,8),(7989150,8),(503441310,8),(32220241950,8),(32715694110,8),(46171074603,7),(16110120960,7),(11814088715,7),(38168309795,7),(11998638080,7),(38177484800,7),(42540628416,10),(50478382063,11),(801045487,11),(46903769835,11)]
def g194 : ℕ := 0x20820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820820
def b194 : ℕ := 0x228a28e69a69a69a59659659659659659659659659659659659649249249259659659659649249249248e38e38e38a1862
def m194 : ℕ := Nat.sub (Nat.shiftLeft 1 299) 1
def w194 : List W := [⟨63,pn_198,pn_199,pn_200,pn_201,0x41040001000000001040000001000040000000041041000000000001041000041000040000001000000000000000,0x0,0x41040001000000001040000001000040000000041041000000000001041000041000040000001000000000000000⟩,⟨4032,pn_202,pn_203,pn_204,pn_205,0x1041041041040001001041001041000040040000000000040001001041041000001001000041040040001040001,0x0,0x1041041041040001001041001041000040040000000000040001001041041000001001000041040040001040001⟩,⟨258048,pn_206,pn_207,pn_208,pn_209,0x1000000000000000000040001040041001000000041041000000000000001001,0x0,0x1000000000000000000040001040041001000000041041000000000000001001⟩,⟨16515072,pn_210,pn_211,pn_212,pn_213,0x1000041001000041000040000001041001041000040001000000000041000040000041000000041040000000,0x0,0x1000041001000041000040000001041001041000040001000000000041000040000041000000041040000000⟩,⟨1056964608,pn_214,pn_215,pn_216,pn_217,0x1000000041040040040000000000040000041000000041040000040000000000000001000000040000000000000040,0x0,0x1000000041040040040000000000040000041000000041040000040000000000000001000000040000000000000040⟩,⟨67645734912,pn_218,pn_219,pn_220,pn_221,0x40000000000000001040000041041041000001000000000001000000040000000041040000000000001001001000000,0x0,0x40000000000000001040000041041041000001000000000001000000040000000041040000000000001001001000000⟩,⟨1090785345,pn_222,pn_223,pn_224,pn_225,0x1041040001041041041000001000000000001001001041000040041040000000000041041001000000,0x0,0x1041040001041041041000001000000000001001001041000040041040000000000041041001000000⟩,⟨2181570690,pn_226,pn_227,pn_228,pn_229,0x1041040040000000000041000000000000000000000000000000001040040000000000000000,0x0,0x1041040040000000000041000000000000000000000000000000001040040000000000000000⟩,⟨4363141380,pn_230,pn_231,pn_232,pn_233,0x1000001041040040000000000000000000000000000000000001040000000000000000001000000000000000000040000,0x0,0x1000001041040040000000000000000000000000000000000001040000000000000000001000000000000000000040000⟩,⟨8726282760,pn_234,pn_235,pn_236,pn_237,0x41001000000000000000001000000041000000040040040000040000040041040040000001000000000000000000,0x0,0x41001000000000000000001000000041000000040040040000040000040041040040000001000000000000000000⟩,⟨17452565520,0x0,pn_238,0x0,pn_238,0x1041041041041040000001040000000000041000041041041040000040001041041041041041041041000000040000001,0x0,0x1041041041041040000001040000000000041000041041041040000040001041041041041041041041000000040000001⟩,⟨34905131040,pn_239,pn_240,pn_241,pn_242,0x40041001041040000000000000041040041001001000001000001001000001000040000001041000040000000,0x0,0x40041001041040000000000000041040041001001000001000001001000001000040000001041000040000000⟩]
abbrev f194 := fnN true 68719476735 6075089166 62644387569 m194 g194
abbrev ex194 := expand_refute true 68719476735 6075089166 62644387569 m194 g194
def r194 := cachedRoots w194 b194 [2043,2045,3039,3055,3063,3067,3069,3070,3071,3579,3581,3835,3837,3963,3965,4027,4029,4091,4093]
lemma rc194 : r194 = rsN m194 g194 b194 13 w194 := by decide +kernel
lemma c194 : chkN 68719476735 6075089166 62644387569 m194 g194 b194 13 l194 w194 = true := by decide +kernel
lemma q213: Q (T r194 2) (f194 13) := by decide +kernel
def q215: List St := E (S r194 2 1) true 68719476735 m194 g194 12
lemma q216: Q (T q215 1) (f194 12) := by decide +kernel
lemma q217: Q (S q215 1 1) (f194 12) := by decide +kernel
lemma q218: Q (S q215 2 1) (f194 12) := by decide +kernel
lemma q219: Q (S q215 3 1) (f194 12) := by decide +kernel
lemma q220: Q (S q215 4 4) (f194 12) := by decide +kernel
lemma q221: Q (S q215 8 3) (f194 12) := by decide +kernel
lemma q222: Q (S q215 11 2) (f194 12) := by decide +kernel
def q224: List St := E (S q215 13 1) true 68719476735 m194 g194 11
lemma q225: Q (T q224 11) (f194 11) := by decide +kernel
lemma q226: Q (D q224 11) (f194 11) := by decide +kernel
lemma q227: Q q224 (f194 11) := qa 11 q225 q226
lemma q223: Q (S q215 13 1) (f194 12) := ex194 9 (S q215 13 1) (by decide +kernel) q227
lemma q228: Q (S q215 14 3) (f194 12) := by decide +kernel
lemma q229: Q (S q215 17 3) (f194 12) := by decide +kernel
lemma q230: Q (S q215 20 5) (f194 12) := by decide +kernel
lemma q231: Q (D q215 25) (f194 12) := by decide +kernel
lemma q232: Q q215 (f194 12) := qa 1 q216 (qb 1 1 q217 (qb 2 1 q218 (qb 3 1 q219 (qb 4 4 q220 (qb 8 3 q221 (qb 11 2 q222 (qb 13 1 q223 (qb 14 3 q228 (qb 17 3 q229 (qb 20 5 q230 q231))))))))))
lemma q214: Q (S r194 2 1) (f194 13) := ex194 10 (S r194 2 1) (by decide +kernel) q232
def q234: List St := E (S r194 3 1) true 68719476735 m194 g194 12
lemma q235: Q (T q234 2) (f194 12) := by decide +kernel
lemma q236: Q (S q234 2 3) (f194 12) := by decide +kernel
lemma q237: Q (S q234 5 6) (f194 12) := by decide +kernel
lemma q238: Q (S q234 11 1) (f194 12) := by decide +kernel
lemma q239: Q (S q234 12 4) (f194 12) := by decide +kernel
lemma q240: Q (D q234 16) (f194 12) := by decide +kernel
lemma q241: Q q234 (f194 12) := qa 2 q235 (qb 2 3 q236 (qb 5 6 q237 (qb 11 1 q238 (qb 12 4 q239 q240))))
lemma q233: Q (S r194 3 1) (f194 13) := ex194 10 (S r194 3 1) (by decide +kernel) q241
def q243: List St := E (S r194 4 1) true 68719476735 m194 g194 12
lemma q244: Q (T q243 1) (f194 12) := by decide +kernel
lemma q245: Q (S q243 1 1) (f194 12) := by decide +kernel
lemma q246: Q (S q243 2 2) (f194 12) := by decide +kernel
def q248: List St := E (S q243 4 1) true 68719476735 m194 g194 11
lemma q249: Q (T q248 16) (f194 11) := by decide +kernel
lemma q250: Q (D q248 16) (f194 11) := by decide +kernel
lemma q251: Q q248 (f194 11) := qa 16 q249 q250
lemma q247: Q (S q243 4 1) (f194 12) := ex194 9 (S q243 4 1) (by decide +kernel) q251
lemma q252: Q (S q243 5 1) (f194 12) := by decide +kernel
lemma q253: Q (S q243 6 4) (f194 12) := by decide +kernel
lemma q254: Q (S q243 10 2) (f194 12) := by decide +kernel
lemma q255: Q (S q243 12 2) (f194 12) := by decide +kernel
def q257: List St := E (S q243 14 1) true 68719476735 m194 g194 11
lemma q258: Q (T q257 5) (f194 11) := by decide +kernel
lemma q259: Q (S q257 5 13) (f194 11) := by decide +kernel
lemma q260: Q (D q257 18) (f194 11) := by decide +kernel
lemma q261: Q q257 (f194 11) := qa 5 q258 (qb 5 13 q259 q260)
lemma q256: Q (S q243 14 1) (f194 12) := ex194 9 (S q243 14 1) (by decide +kernel) q261
def q263: List St := E (S q243 15 1) true 68719476735 m194 g194 11
lemma q264: Q (T q263 7) (f194 11) := by decide +kernel
lemma q265: Q (S q263 7 19) (f194 11) := by decide +kernel
lemma q266: Q (D q263 26) (f194 11) := by decide +kernel
lemma q267: Q q263 (f194 11) := qa 7 q264 (qb 7 19 q265 q266)
lemma q262: Q (S q243 15 1) (f194 12) := ex194 9 (S q243 15 1) (by decide +kernel) q267
lemma q268: Q (S q243 16 4) (f194 12) := by decide +kernel
lemma q269: Q (S q243 20 2) (f194 12) := by decide +kernel
lemma q270: Q (S q243 22 2) (f194 12) := by decide +kernel
lemma q271: Q (D q243 24) (f194 12) := by decide +kernel
lemma q272: Q q243 (f194 12) := qa 1 q244 (qb 1 1 q245 (qb 2 2 q246 (qb 4 1 q247 (qb 5 1 q252 (qb 6 4 q253 (qb 10 2 q254 (qb 12 2 q255 (qb 14 1 q256 (qb 15 1 q262 (qb 16 4 q268 (qb 20 2 q269 (qb 22 2 q270 q271))))))))))))
lemma q242: Q (S r194 4 1) (f194 13) := ex194 10 (S r194 4 1) (by decide +kernel) q272
def q274: List St := E (S r194 5 1) true 68719476735 m194 g194 12
lemma q275: Q (T q274 1) (f194 12) := by decide +kernel
def q277: List St := E (S q274 1 1) true 68719476735 m194 g194 11
lemma q278: Q (T q277 13) (f194 11) := by decide +kernel
lemma q279: Q (D q277 13) (f194 11) := by decide +kernel
lemma q280: Q q277 (f194 11) := qa 13 q278 q279
lemma q276: Q (S q274 1 1) (f194 12) := ex194 9 (S q274 1 1) (by decide +kernel) q280
lemma q281: Q (S q274 2 2) (f194 12) := by decide +kernel
lemma q282: Q (S q274 4 1) (f194 12) := by decide +kernel
lemma q283: Q (S q274 5 4) (f194 12) := by decide +kernel
lemma q284: Q (S q274 9 2) (f194 12) := by decide +kernel
lemma q285: Q (S q274 11 1) (f194 12) := by decide +kernel
lemma q286: Q (S q274 12 1) (f194 12) := by decide +kernel
def q288: List St := E (S q274 13 1) true 68719476735 m194 g194 11
lemma q289: Q (T q288 18) (f194 11) := by decide +kernel
lemma q290: Q (D q288 18) (f194 11) := by decide +kernel
lemma q291: Q q288 (f194 11) := qa 18 q289 q290
lemma q287: Q (S q274 13 1) (f194 12) := ex194 9 (S q274 13 1) (by decide +kernel) q291
lemma q292: Q (S q274 14 4) (f194 12) := by decide +kernel
lemma q293: Q (D q274 18) (f194 12) := by decide +kernel
lemma q294: Q q274 (f194 12) := qa 1 q275 (qb 1 1 q276 (qb 2 2 q281 (qb 4 1 q282 (qb 5 4 q283 (qb 9 2 q284 (qb 11 1 q285 (qb 12 1 q286 (qb 13 1 q287 (qb 14 4 q292 q293)))))))))
lemma q273: Q (S r194 5 1) (f194 13) := ex194 10 (S r194 5 1) (by decide +kernel) q294
def q296: List St := E (S r194 6 1) true 68719476735 m194 g194 12
def q298: List St := E (T q296 1) true 68719476735 m194 g194 11
lemma q299: Q (T q298 3) (f194 11) := by decide +kernel
lemma q300: Q (S q298 3 2) (f194 11) := by decide +kernel
lemma q301: Q (S q298 5 6) (f194 11) := by decide +kernel
lemma q302: Q (D q298 11) (f194 11) := by decide +kernel
lemma q303: Q q298 (f194 11) := qa 3 q299 (qb 3 2 q300 (qb 5 6 q301 q302))
lemma q297: Q (T q296 1) (f194 12) := ex194 9 (T q296 1) (by decide +kernel) q303
def q305: List St := E (S q296 1 1) true 68719476735 m194 g194 11
lemma q306: Q (T q305 8) (f194 11) := by decide +kernel
lemma q307: Q (S q305 8 2) (f194 11) := by decide +kernel
lemma q308: Q (S q305 10 4) (f194 11) := by decide +kernel
lemma q309: Q (S q305 14 3) (f194 11) := by decide +kernel
lemma q310: Q (S q305 17 1) (f194 11) := by decide +kernel
lemma q311: Q (S q305 18 13) (f194 11) := by decide +kernel
lemma q312: Q (D q305 31) (f194 11) := by decide +kernel
lemma q313: Q q305 (f194 11) := qa 8 q306 (qb 8 2 q307 (qb 10 4 q308 (qb 14 3 q309 (qb 17 1 q310 (qb 18 13 q311 q312)))))
lemma q304: Q (S q296 1 1) (f194 12) := ex194 9 (S q296 1 1) (by decide +kernel) q313
def q315: List St := E (S q296 2 1) true 68719476735 m194 g194 11
lemma q316: Q (T q315 8) (f194 11) := by decide +kernel
lemma q317: Q (S q315 8 7) (f194 11) := by decide +kernel
lemma q318: Q (D q315 15) (f194 11) := by decide +kernel
lemma q319: Q q315 (f194 11) := qa 8 q316 (qb 8 7 q317 q318)
lemma q314: Q (S q296 2 1) (f194 12) := ex194 9 (S q296 2 1) (by decide +kernel) q319
lemma q320: Q (S q296 3 1) (f194 12) := by decide +kernel
def q322: List St := E (S q296 4 1) true 68719476735 m194 g194 11
lemma q323: Q (T q322 3) (f194 11) := by decide +kernel
lemma q324: Q (S q322 3 4) (f194 11) := by decide +kernel
lemma q325: Q (S q322 7 3) (f194 11) := by decide +kernel
lemma q326: Q (S q322 10 7) (f194 11) := by decide +kernel
lemma q327: Q (S q322 17 6) (f194 11) := by decide +kernel
lemma q328: Q (D q322 23) (f194 11) := by decide +kernel
lemma q329: Q q322 (f194 11) := qa 3 q323 (qb 3 4 q324 (qb 7 3 q325 (qb 10 7 q326 (qb 17 6 q327 q328))))
lemma q321: Q (S q296 4 1) (f194 12) := ex194 9 (S q296 4 1) (by decide +kernel) q329
def q331: List St := E (S q296 5 1) true 68719476735 m194 g194 11
lemma q332: Q (T q331 9) (f194 11) := by decide +kernel
lemma q333: Q (D q331 9) (f194 11) := by decide +kernel
lemma q334: Q q331 (f194 11) := qa 9 q332 q333
lemma q330: Q (S q296 5 1) (f194 12) := ex194 9 (S q296 5 1) (by decide +kernel) q334
lemma q335: Q (S q296 6 1) (f194 12) := by decide +kernel
def q337: List St := E (S q296 7 1) true 68719476735 m194 g194 11
lemma q338: Q (T q337 6) (f194 11) := by decide +kernel
lemma q339: Q (S q337 6 7) (f194 11) := by decide +kernel
lemma q340: Q (D q337 13) (f194 11) := by decide +kernel
lemma q341: Q q337 (f194 11) := qa 6 q338 (qb 6 7 q339 q340)
lemma q336: Q (S q296 7 1) (f194 12) := ex194 9 (S q296 7 1) (by decide +kernel) q341
lemma q342: Q (S q296 8 3) (f194 12) := by decide +kernel
def q344: List St := E (S q296 11 1) true 68719476735 m194 g194 11
lemma q345: Q (T q344 4) (f194 11) := by decide +kernel
lemma q346: Q (S q344 4 4) (f194 11) := by decide +kernel
lemma q347: Q (S q344 8 8) (f194 11) := by decide +kernel
lemma q348: Q (S q344 16 8) (f194 11) := by decide +kernel
lemma q349: Q (S q344 24 8) (f194 11) := by decide +kernel
lemma q350: Q (D q344 32) (f194 11) := by decide +kernel
lemma q351: Q q344 (f194 11) := qa 4 q345 (qb 4 4 q346 (qb 8 8 q347 (qb 16 8 q348 (qb 24 8 q349 q350))))
lemma q343: Q (S q296 11 1) (f194 12) := ex194 9 (S q296 11 1) (by decide +kernel) q351
def q353: List St := E (S q296 12 1) true 68719476735 m194 g194 11
lemma q354: Q (T q353 8) (f194 11) := by decide +kernel
lemma q355: Q (S q353 8 6) (f194 11) := by decide +kernel
lemma q356: Q (S q353 14 5) (f194 11) := by decide +kernel
lemma q357: Q (D q353 19) (f194 11) := by decide +kernel
lemma q358: Q q353 (f194 11) := qa 8 q354 (qb 8 6 q355 (qb 14 5 q356 q357))
lemma q352: Q (S q296 12 1) (f194 12) := ex194 9 (S q296 12 1) (by decide +kernel) q358
def q360: List St := E (S q296 13 1) true 68719476735 m194 g194 11
lemma q361: Q (T q360 12) (f194 11) := by decide +kernel
lemma q362: Q (D q360 12) (f194 11) := by decide +kernel
lemma q363: Q q360 (f194 11) := qa 12 q361 q362
lemma q359: Q (S q296 13 1) (f194 12) := ex194 9 (S q296 13 1) (by decide +kernel) q363
def q365: List St := E (S q296 14 1) true 68719476735 m194 g194 11
lemma q366: Q (T q365 6) (f194 11) := by decide +kernel
lemma q367: Q (S q365 6 12) (f194 11) := by decide +kernel
lemma q368: Q (D q365 18) (f194 11) := by decide +kernel
lemma q369: Q q365 (f194 11) := qa 6 q366 (qb 6 12 q367 q368)
lemma q364: Q (S q296 14 1) (f194 12) := ex194 9 (S q296 14 1) (by decide +kernel) q369
def q371: List St := E (S q296 15 1) true 68719476735 m194 g194 11
lemma q372: Q (T q371 11) (f194 11) := by decide +kernel
lemma q373: Q (D q371 11) (f194 11) := by decide +kernel
lemma q374: Q q371 (f194 11) := qa 11 q372 q373
lemma q370: Q (S q296 15 1) (f194 12) := ex194 9 (S q296 15 1) (by decide +kernel) q374
lemma q375: Q (S q296 16 2) (f194 12) := by decide +kernel
lemma q376: Q (S q296 18 1) (f194 12) := by decide +kernel
def q378: List St := E (S q296 19 1) true 68719476735 m194 g194 11
def q380: List St := E (T q378 1) true 68719476735 m194 g194 10
lemma q381: Q (T q380 3) (f194 10) := by decide +kernel
def q383: List St := E (S q380 3 1) true 68719476735 m194 g194 9
lemma q384: Q (T q383 26) (f194 9) := by decide +kernel
lemma q385: Q (D q383 26) (f194 9) := by decide +kernel
lemma q386: Q q383 (f194 9) := qa 26 q384 q385
lemma q382: Q (S q380 3 1) (f194 10) := ex194 7 (S q380 3 1) (by decide +kernel) q386
lemma q387: Q (D q380 4) (f194 10) := by decide +kernel
lemma q388: Q q380 (f194 10) := qa 3 q381 (qb 3 1 q382 q387)
lemma q379: Q (T q378 1) (f194 11) := ex194 8 (T q378 1) (by decide +kernel) q388
lemma q389: Q (S q378 1 2) (f194 11) := by decide +kernel
def q391: List St := E (S q378 3 1) true 68719476735 m194 g194 10
lemma q392: Q (T q391 6) (f194 10) := by decide +kernel
lemma q393: Q (S q391 6 3) (f194 10) := by decide +kernel
def q395: List St := E (S q391 9 1) true 68719476735 m194 g194 9
lemma q396: Q (T q395 27) (f194 9) := by decide +kernel
lemma q397: Q (D q395 27) (f194 9) := by decide +kernel
lemma q398: Q q395 (f194 9) := qa 27 q396 q397
lemma q394: Q (S q391 9 1) (f194 10) := ex194 7 (S q391 9 1) (by decide +kernel) q398
lemma q399: Q (S q391 10 4) (f194 10) := by decide +kernel
lemma q400: Q (S q391 14 18) (f194 10) := by decide +kernel
lemma q401: Q (D q391 32) (f194 10) := by decide +kernel
lemma q402: Q q391 (f194 10) := qa 6 q392 (qb 6 3 q393 (qb 9 1 q394 (qb 10 4 q399 (qb 14 18 q400 q401))))
lemma q390: Q (S q378 3 1) (f194 11) := ex194 8 (S q378 3 1) (by decide +kernel) q402
lemma q403: Q (S q378 4 7) (f194 11) := by decide +kernel
lemma q404: Q (S q378 11 3) (f194 11) := by decide +kernel
lemma q405: Q (S q378 14 3) (f194 11) := by decide +kernel
lemma q406: Q (S q378 17 9) (f194 11) := by decide +kernel
lemma q407: Q (S q378 26 8) (f194 11) := by decide +kernel
lemma q408: Q (D q378 34) (f194 11) := by decide +kernel
lemma q409: Q q378 (f194 11) := qa 1 q379 (qb 1 2 q389 (qb 3 1 q390 (qb 4 7 q403 (qb 11 3 q404 (qb 14 3 q405 (qb 17 9 q406 (qb 26 8 q407 q408)))))))
lemma q377: Q (S q296 19 1) (f194 12) := ex194 9 (S q296 19 1) (by decide +kernel) q409
def q411: List St := E (S q296 20 1) true 68719476735 m194 g194 11
lemma q412: Q (T q411 2) (f194 11) := by decide +kernel
def q414: List St := E (S q411 2 1) true 68719476735 m194 g194 10
lemma q415: Q (T q414 9) (f194 10) := by decide +kernel
lemma q416: Q (D q414 9) (f194 10) := by decide +kernel
lemma q417: Q q414 (f194 10) := qa 9 q415 q416
lemma q413: Q (S q411 2 1) (f194 11) := ex194 8 (S q411 2 1) (by decide +kernel) q417
lemma q418: Q (S q411 3 3) (f194 11) := by decide +kernel
lemma q419: Q (S q411 6 4) (f194 11) := by decide +kernel
def q421: List St := E (S q411 10 1) true 68719476735 m194 g194 10
lemma q422: Q (T q421 5) (f194 10) := by decide +kernel
lemma q423: Q (S q421 5 2) (f194 10) := by decide +kernel
lemma q424: Q (S q421 7 9) (f194 10) := by decide +kernel
lemma q425: Q (D q421 16) (f194 10) := by decide +kernel
lemma q426: Q q421 (f194 10) := qa 5 q422 (qb 5 2 q423 (qb 7 9 q424 q425))
lemma q420: Q (S q411 10 1) (f194 11) := ex194 8 (S q411 10 1) (by decide +kernel) q426
lemma q427: Q (S q411 11 1) (f194 11) := by decide +kernel
lemma q428: Q (S q411 12 4) (f194 11) := by decide +kernel
lemma q429: Q (S q411 16 4) (f194 11) := by decide +kernel
lemma q430: Q (D q411 20) (f194 11) := by decide +kernel
lemma q431: Q q411 (f194 11) := qa 2 q412 (qb 2 1 q413 (qb 3 3 q418 (qb 6 4 q419 (qb 10 1 q420 (qb 11 1 q427 (qb 12 4 q428 (qb 16 4 q429 q430)))))))
lemma q410: Q (S q296 20 1) (f194 12) := ex194 9 (S q296 20 1) (by decide +kernel) q431
lemma q432: Q (S q296 21 6) (f194 12) := by decide +kernel
def q434: List St := E (S q296 27 1) true 68719476735 m194 g194 11
lemma q435: Q (T q434 23) (f194 11) := by decide +kernel
lemma q436: Q (D q434 23) (f194 11) := by decide +kernel
lemma q437: Q q434 (f194 11) := qa 23 q435 q436
lemma q433: Q (S q296 27 1) (f194 12) := ex194 9 (S q296 27 1) (by decide +kernel) q437
def q439: List St := E (S q296 28 1) true 68719476735 m194 g194 11
lemma q440: Q (T q439 2) (f194 11) := by decide +kernel
lemma q441: Q (S q439 2 6) (f194 11) := by decide +kernel
lemma q442: Q (S q439 8 15) (f194 11) := by decide +kernel
lemma q443: Q (D q439 23) (f194 11) := by decide +kernel
lemma q444: Q q439 (f194 11) := qa 2 q440 (qb 2 6 q441 (qb 8 15 q442 q443))
lemma q438: Q (S q296 28 1) (f194 12) := ex194 9 (S q296 28 1) (by decide +kernel) q444
lemma q445: Q (S q296 29 1) (f194 12) := by decide +kernel
lemma q446: Q (S q296 30 1) (f194 12) := by decide +kernel
def q448: List St := E (S q296 31 1) true 68719476735 m194 g194 11
lemma q449: Q (T q448 18) (f194 11) := by decide +kernel
lemma q450: Q (D q448 18) (f194 11) := by decide +kernel
lemma q451: Q q448 (f194 11) := qa 18 q449 q450
lemma q447: Q (S q296 31 1) (f194 12) := ex194 9 (S q296 31 1) (by decide +kernel) q451
lemma q452: Q (S q296 32 1) (f194 12) := by decide +kernel
lemma q453: Q (S q296 33 1) (f194 12) := by decide +kernel
lemma q454: Q (S q296 34 3) (f194 12) := by decide +kernel
lemma q455: Q (S q296 37 3) (f194 12) := by decide +kernel
lemma q456: Q (D q296 40) (f194 12) := by decide +kernel
lemma q457: Q q296 (f194 12) := qa 1 q297 (qb 1 1 q304 (qb 2 1 q314 (qb 3 1 q320 (qb 4 1 q321 (qb 5 1 q330 (qb 6 1 q335 (qb 7 1 q336 (qb 8 3 q342 (qb 11 1 q343 (qb 12 1 q352 (qb 13 1 q359 (qb 14 1 q364 (qb 15 1 q370 (qb 16 2 q375 (qb 18 1 q376 (qb 19 1 q377 (qb 20 1 q410 (qb 21 6 q432 (qb 27 1 q433 (qb 28 1 q438 (qb 29 1 q445 (qb 30 1 q446 (qb 31 1 q447 (qb 32 1 q452 (qb 33 1 q453 (qb 34 3 q454 (qb 37 3 q455 q456)))))))))))))))))))))))))))
lemma q295: Q (S r194 6 1) (f194 13) := ex194 10 (S r194 6 1) (by decide +kernel) q457
def q459: List St := E (S r194 7 1) true 68719476735 m194 g194 12
lemma q460: Q (T q459 2) (f194 12) := by decide +kernel
def q462: List St := E (S q459 2 1) true 68719476735 m194 g194 11
lemma q463: Q (T q462 14) (f194 11) := by decide +kernel
lemma q464: Q (D q462 14) (f194 11) := by decide +kernel
lemma q465: Q q462 (f194 11) := qa 14 q463 q464
lemma q461: Q (S q459 2 1) (f194 12) := ex194 9 (S q459 2 1) (by decide +kernel) q465
lemma q466: Q (S q459 3 4) (f194 12) := by decide +kernel
lemma q467: Q (S q459 7 1) (f194 12) := by decide +kernel
lemma q468: Q (S q459 8 4) (f194 12) := by decide +kernel
lemma q469: Q (D q459 12) (f194 12) := by decide +kernel
lemma q470: Q q459 (f194 12) := qa 2 q460 (qb 2 1 q461 (qb 3 4 q466 (qb 7 1 q467 (qb 8 4 q468 q469))))
lemma q458: Q (S r194 7 1) (f194 13) := ex194 10 (S r194 7 1) (by decide +kernel) q470
def q472: List St := E (S r194 8 1) true 68719476735 m194 g194 12
def q474: List St := E (T q472 1) true 68719476735 m194 g194 11
lemma q475: Q (T q474 4) (f194 11) := by decide +kernel
lemma q476: Q (S q474 4 3) (f194 11) := by decide +kernel
lemma q477: Q (S q474 7 5) (f194 11) := by decide +kernel
lemma q478: Q (S q474 12 7) (f194 11) := by decide +kernel
lemma q479: Q (D q474 19) (f194 11) := by decide +kernel
lemma q480: Q q474 (f194 11) := qa 4 q475 (qb 4 3 q476 (qb 7 5 q477 (qb 12 7 q478 q479)))
lemma q473: Q (T q472 1) (f194 12) := ex194 9 (T q472 1) (by decide +kernel) q480
lemma q481: Q (S q472 1 1) (f194 12) := by decide +kernel
def q483: List St := E (S q472 2 1) true 68719476735 m194 g194 11
lemma q484: Q (T q483 2) (f194 11) := by decide +kernel
lemma q485: Q (S q483 2 6) (f194 11) := by decide +kernel
lemma q486: Q (S q483 8 1) (f194 11) := by decide +kernel
lemma q487: Q (S q483 9 4) (f194 11) := by decide +kernel
lemma q488: Q (S q483 13 6) (f194 11) := by decide +kernel
lemma q489: Q (S q483 19 3) (f194 11) := by decide +kernel
def q491: List St := E (S q483 22 1) true 68719476735 m194 g194 10
lemma q492: Q (T q491 3) (f194 10) := by decide +kernel
lemma q493: Q (D q491 3) (f194 10) := by decide +kernel
lemma q494: Q q491 (f194 10) := qa 3 q492 q493
lemma q490: Q (S q483 22 1) (f194 11) := ex194 8 (S q483 22 1) (by decide +kernel) q494
lemma q495: Q (D q483 23) (f194 11) := by decide +kernel
lemma q496: Q q483 (f194 11) := qa 2 q484 (qb 2 6 q485 (qb 8 1 q486 (qb 9 4 q487 (qb 13 6 q488 (qb 19 3 q489 (qb 22 1 q490 q495))))))
lemma q482: Q (S q472 2 1) (f194 12) := ex194 9 (S q472 2 1) (by decide +kernel) q496
lemma q497: Q (S q472 3 2) (f194 12) := by decide +kernel
def q499: List St := E (S q472 5 1) true 68719476735 m194 g194 11
lemma q500: Q (T q499 10) (f194 11) := by decide +kernel
lemma q501: Q (S q499 10 10) (f194 11) := by decide +kernel
lemma q502: Q (D q499 20) (f194 11) := by decide +kernel
lemma q503: Q q499 (f194 11) := qa 10 q500 (qb 10 10 q501 q502)
lemma q498: Q (S q472 5 1) (f194 12) := ex194 9 (S q472 5 1) (by decide +kernel) q503
def q505: List St := E (S q472 6 1) true 68719476735 m194 g194 11
lemma q506: Q (T q505 7) (f194 11) := by decide +kernel
lemma q507: Q (S q505 7 5) (f194 11) := by decide +kernel
lemma q508: Q (S q505 12 5) (f194 11) := by decide +kernel
lemma q509: Q (D q505 17) (f194 11) := by decide +kernel
lemma q510: Q q505 (f194 11) := qa 7 q506 (qb 7 5 q507 (qb 12 5 q508 q509))
lemma q504: Q (S q472 6 1) (f194 12) := ex194 9 (S q472 6 1) (by decide +kernel) q510
lemma q511: Q (S q472 7 1) (f194 12) := by decide +kernel
def q513: List St := E (S q472 8 1) true 68719476735 m194 g194 11
lemma q514: Q (T q513 11) (f194 11) := by decide +kernel
lemma q515: Q (D q513 11) (f194 11) := by decide +kernel
lemma q516: Q q513 (f194 11) := qa 11 q514 q515
lemma q512: Q (S q472 8 1) (f194 12) := ex194 9 (S q472 8 1) (by decide +kernel) q516
lemma q517: Q (S q472 9 3) (f194 12) := by decide +kernel
def q519: List St := E (S q472 12 1) true 68719476735 m194 g194 11
lemma q520: Q (T q519 23) (f194 11) := by decide +kernel
lemma q521: Q (D q519 23) (f194 11) := by decide +kernel
lemma q522: Q q519 (f194 11) := qa 23 q520 q521
lemma q518: Q (S q472 12 1) (f194 12) := ex194 9 (S q472 12 1) (by decide +kernel) q522
def q524: List St := E (S q472 13 1) true 68719476735 m194 g194 11
lemma q525: Q (T q524 13) (f194 11) := by decide +kernel
def q527: List St := E (S q524 13 1) true 68719476735 m194 g194 10
lemma q528: Q (T q527 3) (f194 10) := by decide +kernel
lemma q529: Q (D q527 3) (f194 10) := by decide +kernel
lemma q530: Q q527 (f194 10) := qa 3 q528 q529
lemma q526: Q (S q524 13 1) (f194 11) := ex194 8 (S q524 13 1) (by decide +kernel) q530
lemma q531: Q (D q524 14) (f194 11) := by decide +kernel
lemma q532: Q q524 (f194 11) := qa 13 q525 (qb 13 1 q526 q531)
lemma q523: Q (S q472 13 1) (f194 12) := ex194 9 (S q472 13 1) (by decide +kernel) q532
def q534: List St := E (S q472 14 1) true 68719476735 m194 g194 11
lemma q535: Q (T q534 7) (f194 11) := by decide +kernel
lemma q536: Q (S q534 7 10) (f194 11) := by decide +kernel
def q538: List St := E (S q534 17 1) true 68719476735 m194 g194 10
lemma q539: Q (T q538 2) (f194 10) := by decide +kernel
lemma q540: Q (S q538 2 1) (f194 10) := by decide +kernel
lemma q541: Q (S q538 3 14) (f194 10) := by decide +kernel
lemma q542: Q (D q538 17) (f194 10) := by decide +kernel
lemma q543: Q q538 (f194 10) := qa 2 q539 (qb 2 1 q540 (qb 3 14 q541 q542))
lemma q537: Q (S q534 17 1) (f194 11) := ex194 8 (S q534 17 1) (by decide +kernel) q543
lemma q544: Q (D q534 18) (f194 11) := by decide +kernel
lemma q545: Q q534 (f194 11) := qa 7 q535 (qb 7 10 q536 (qb 17 1 q537 q544))
lemma q533: Q (S q472 14 1) (f194 12) := ex194 9 (S q472 14 1) (by decide +kernel) q545
lemma q546: Q (S q472 15 1) (f194 12) := by decide +kernel
lemma q547: Q (S q472 16 1) (f194 12) := by decide +kernel
lemma q548: Q (S q472 17 1) (f194 12) := by decide +kernel
def q550: List St := E (S q472 18 1) true 68719476735 m194 g194 11
lemma q551: Q (T q550 13) (f194 11) := by decide +kernel
lemma q552: Q (S q550 13 4) (f194 11) := by decide +kernel
def q554: List St := E (S q550 17 1) true 68719476735 m194 g194 10
lemma q555: Q (T q554 16) (f194 10) := by decide +kernel
lemma q556: Q (S q554 16 2) (f194 10) := by decide +kernel
lemma q557: Q (D q554 18) (f194 10) := by decide +kernel
lemma q558: Q q554 (f194 10) := qa 16 q555 (qb 16 2 q556 q557)
lemma q553: Q (S q550 17 1) (f194 11) := ex194 8 (S q550 17 1) (by decide +kernel) q558
def q560: List St := E (S q550 18 1) true 68719476735 m194 g194 10
lemma q561: Q (T q560 15) (f194 10) := by decide +kernel
lemma q562: Q (D q560 15) (f194 10) := by decide +kernel
lemma q563: Q q560 (f194 10) := qa 15 q561 q562
lemma q559: Q (S q550 18 1) (f194 11) := ex194 8 (S q550 18 1) (by decide +kernel) q563
lemma q564: Q (S q550 19 4) (f194 11) := by decide +kernel
def q566: List St := E (S q550 23 1) true 68719476735 m194 g194 10
lemma q567: Q (T q566 2) (f194 10) := by decide +kernel
lemma q568: Q (S q566 2 12) (f194 10) := by decide +kernel
lemma q569: Q (S q566 14 4) (f194 10) := by decide +kernel
lemma q570: Q (D q566 18) (f194 10) := by decide +kernel
lemma q571: Q q566 (f194 10) := qa 2 q567 (qb 2 12 q568 (qb 14 4 q569 q570))
lemma q565: Q (S q550 23 1) (f194 11) := ex194 8 (S q550 23 1) (by decide +kernel) q571
lemma q572: Q (S q550 24 3) (f194 11) := by decide +kernel
lemma q573: Q (S q550 27 1) (f194 11) := by decide +kernel
lemma q574: Q (S q550 28 7) (f194 11) := by decide +kernel
lemma q575: Q (D q550 35) (f194 11) := by decide +kernel
lemma q576: Q q550 (f194 11) := qa 13 q551 (qb 13 4 q552 (qb 17 1 q553 (qb 18 1 q559 (qb 19 4 q564 (qb 23 1 q565 (qb 24 3 q572 (qb 27 1 q573 (qb 28 7 q574 q575))))))))
lemma q549: Q (S q472 18 1) (f194 12) := ex194 9 (S q472 18 1) (by decide +kernel) q576
lemma q577: Q (S q472 19 1) (f194 12) := by decide +kernel
def q579: List St := E (S q472 20 1) true 68719476735 m194 g194 11
lemma q580: Q (T q579 14) (f194 11) := by decide +kernel
def q582: List St := E (S q579 14 1) true 68719476735 m194 g194 10
lemma q583: Q (T q582 6) (f194 10) := by decide +kernel
lemma q584: Q (D q582 6) (f194 10) := by decide +kernel
lemma q585: Q q582 (f194 10) := qa 6 q583 q584
lemma q581: Q (S q579 14 1) (f194 11) := ex194 8 (S q579 14 1) (by decide +kernel) q585
lemma q586: Q (D q579 15) (f194 11) := by decide +kernel
lemma q587: Q q579 (f194 11) := qa 14 q580 (qb 14 1 q581 q586)
lemma q578: Q (S q472 20 1) (f194 12) := ex194 9 (S q472 20 1) (by decide +kernel) q587
def q589: List St := E (S q472 21 1) true 68719476735 m194 g194 11
lemma q590: Q (T q589 2) (f194 11) := by decide +kernel
def q592: List St := E (S q589 2 1) true 68719476735 m194 g194 10
lemma q593: Q (T q592 15) (f194 10) := by decide +kernel
lemma q594: Q (D q592 15) (f194 10) := by decide +kernel
lemma q595: Q q592 (f194 10) := qa 15 q593 q594
lemma q591: Q (S q589 2 1) (f194 11) := ex194 8 (S q589 2 1) (by decide +kernel) q595
lemma q596: Q (S q589 3 9) (f194 11) := by decide +kernel
lemma q597: Q (S q589 12 3) (f194 11) := by decide +kernel
lemma q598: Q (S q589 15 5) (f194 11) := by decide +kernel
lemma q599: Q (D q589 20) (f194 11) := by decide +kernel
lemma q600: Q q589 (f194 11) := qa 2 q590 (qb 2 1 q591 (qb 3 9 q596 (qb 12 3 q597 (qb 15 5 q598 q599))))
lemma q588: Q (S q472 21 1) (f194 12) := ex194 9 (S q472 21 1) (by decide +kernel) q600
lemma q601: Q (S q472 22 1) (f194 12) := by decide +kernel
def q603: List St := E (S q472 23 1) true 68719476735 m194 g194 11
lemma q604: Q (T q603 17) (f194 11) := by decide +kernel
lemma q605: Q (D q603 17) (f194 11) := by decide +kernel
lemma q606: Q q603 (f194 11) := qa 17 q604 q605
lemma q602: Q (S q472 23 1) (f194 12) := ex194 9 (S q472 23 1) (by decide +kernel) q606
lemma q607: Q (S q472 24 3) (f194 12) := by decide +kernel
lemma q608: Q (S q472 27 1) (f194 12) := by decide +kernel
def q610: List St := E (S q472 28 1) true 68719476735 m194 g194 11
lemma q611: Q (T q610 4) (f194 11) := by decide +kernel
lemma q612: Q (S q610 4 3) (f194 11) := by decide +kernel
lemma q613: Q (S q610 7 11) (f194 11) := by decide +kernel
lemma q614: Q (S q610 18 1) (f194 11) := by decide +kernel
def q616: List St := E (S q610 19 1) true 68719476735 m194 g194 10
lemma q617: Q (T q616 24) (f194 10) := by decide +kernel
lemma q618: Q (D q616 24) (f194 10) := by decide +kernel
lemma q619: Q q616 (f194 10) := qa 24 q617 q618
lemma q615: Q (S q610 19 1) (f194 11) := ex194 8 (S q610 19 1) (by decide +kernel) q619
lemma q620: Q (D q610 20) (f194 11) := by decide +kernel
lemma q621: Q q610 (f194 11) := qa 4 q611 (qb 4 3 q612 (qb 7 11 q613 (qb 18 1 q614 (qb 19 1 q615 q620))))
lemma q609: Q (S q472 28 1) (f194 12) := ex194 9 (S q472 28 1) (by decide +kernel) q621
lemma q622: Q (S q472 29 1) (f194 12) := by decide +kernel
def q624: List St := E (S q472 30 1) true 68719476735 m194 g194 11
def q626: List St := E (T q624 1) true 68719476735 m194 g194 10
lemma q627: Q (T q626 9) (f194 10) := by decide +kernel
lemma q628: Q (D q626 9) (f194 10) := by decide +kernel
lemma q629: Q q626 (f194 10) := qa 9 q627 q628
lemma q625: Q (T q624 1) (f194 11) := ex194 8 (T q624 1) (by decide +kernel) q629
def q631: List St := E (S q624 1 1) true 68719476735 m194 g194 10
lemma q632: Q (T q631 2) (f194 10) := by decide +kernel
lemma q633: Q (S q631 2 3) (f194 10) := by decide +kernel
lemma q634: Q (S q631 5 1) (f194 10) := by decide +kernel
def q636: List St := E (S q631 6 1) true 68719476735 m194 g194 9
lemma q637: Q (T q636 13) (f194 9) := by decide +kernel
lemma q638: Q (D q636 13) (f194 9) := by decide +kernel
lemma q639: Q q636 (f194 9) := qa 13 q637 q638
lemma q635: Q (S q631 6 1) (f194 10) := ex194 7 (S q631 6 1) (by decide +kernel) q639
lemma q640: Q (S q631 7 4) (f194 10) := by decide +kernel
lemma q641: Q (S q631 11 2) (f194 10) := by decide +kernel
lemma q642: Q (S q631 13 4) (f194 10) := by decide +kernel
lemma q643: Q (S q631 17 7) (f194 10) := by decide +kernel
lemma q644: Q (D q631 24) (f194 10) := by decide +kernel
lemma q645: Q q631 (f194 10) := qa 2 q632 (qb 2 3 q633 (qb 5 1 q634 (qb 6 1 q635 (qb 7 4 q640 (qb 11 2 q641 (qb 13 4 q642 (qb 17 7 q643 q644)))))))
lemma q630: Q (S q624 1 1) (f194 11) := ex194 8 (S q624 1 1) (by decide +kernel) q645
def q647: List St := E (S q624 2 1) true 68719476735 m194 g194 10
lemma q648: Q (T q647 2) (f194 10) := by decide +kernel
lemma q649: Q (S q647 2 1) (f194 10) := by decide +kernel
lemma q650: Q (S q647 3 4) (f194 10) := by decide +kernel
lemma q651: Q (S q647 7 8) (f194 10) := by decide +kernel
lemma q652: Q (D q647 15) (f194 10) := by decide +kernel
lemma q653: Q q647 (f194 10) := qa 2 q648 (qb 2 1 q649 (qb 3 4 q650 (qb 7 8 q651 q652)))
lemma q646: Q (S q624 2 1) (f194 11) := ex194 8 (S q624 2 1) (by decide +kernel) q653
lemma q654: Q (S q624 3 1) (f194 11) := by decide +kernel
def q656: List St := E (S q624 4 1) true 68719476735 m194 g194 10
lemma q657: Q (T q656 13) (f194 10) := by decide +kernel
lemma q658: Q (D q656 13) (f194 10) := by decide +kernel
lemma q659: Q q656 (f194 10) := qa 13 q657 q658
lemma q655: Q (S q624 4 1) (f194 11) := ex194 8 (S q624 4 1) (by decide +kernel) q659
lemma q660: Q (S q624 5 6) (f194 11) := by decide +kernel
lemma q661: Q (S q624 11 1) (f194 11) := by decide +kernel
lemma q662: Q (S q624 12 3) (f194 11) := by decide +kernel
lemma q663: Q (S q624 15 2) (f194 11) := by decide +kernel
lemma q664: Q (S q624 17 3) (f194 11) := by decide +kernel
lemma q665: Q (S q624 20 6) (f194 11) := by decide +kernel
lemma q666: Q (D q624 26) (f194 11) := by decide +kernel
lemma q667: Q q624 (f194 11) := qa 1 q625 (qb 1 1 q630 (qb 2 1 q646 (qb 3 1 q654 (qb 4 1 q655 (qb 5 6 q660 (qb 11 1 q661 (qb 12 3 q662 (qb 15 2 q663 (qb 17 3 q664 (qb 20 6 q665 q666))))))))))
lemma q623: Q (S q472 30 1) (f194 12) := ex194 9 (S q472 30 1) (by decide +kernel) q667
lemma q668: Q (S q472 31 3) (f194 12) := by decide +kernel
def q670: List St := E (S q472 34 1) true 68719476735 m194 g194 11
lemma q671: Q (T q670 6) (f194 11) := by decide +kernel
lemma q672: Q (D q670 6) (f194 11) := by decide +kernel
lemma q673: Q q670 (f194 11) := qa 6 q671 q672
lemma q669: Q (S q472 34 1) (f194 12) := ex194 9 (S q472 34 1) (by decide +kernel) q673
lemma q674: Q (S q472 35 4) (f194 12) := by decide +kernel
lemma q675: Q (S q472 39 6) (f194 12) := by decide +kernel
lemma q676: Q (D q472 45) (f194 12) := by decide +kernel
lemma q677: Q q472 (f194 12) := qa 1 q473 (qb 1 1 q481 (qb 2 1 q482 (qb 3 2 q497 (qb 5 1 q498 (qb 6 1 q504 (qb 7 1 q511 (qb 8 1 q512 (qb 9 3 q517 (qb 12 1 q518 (qb 13 1 q523 (qb 14 1 q533 (qb 15 1 q546 (qb 16 1 q547 (qb 17 1 q548 (qb 18 1 q549 (qb 19 1 q577 (qb 20 1 q578 (qb 21 1 q588 (qb 22 1 q601 (qb 23 1 q602 (qb 24 3 q607 (qb 27 1 q608 (qb 28 1 q609 (qb 29 1 q622 (qb 30 1 q623 (qb 31 3 q668 (qb 34 1 q669 (qb 35 4 q674 (qb 39 6 q675 q676)))))))))))))))))))))))))))))
lemma q471: Q (S r194 8 1) (f194 13) := ex194 10 (S r194 8 1) (by decide +kernel) q677
lemma q678: Q (S r194 9 5) (f194 13) := by decide +kernel
def q680: List St := E (S r194 14 1) true 68719476735 m194 g194 12
lemma q681: Q (T q680 1) (f194 12) := by decide +kernel
lemma q682: Q (S q680 1 1) (f194 12) := by decide +kernel
lemma q683: Q (D q680 2) (f194 12) := by decide +kernel
lemma q684: Q q680 (f194 12) := qa 1 q681 (qb 1 1 q682 q683)
lemma q679: Q (S r194 14 1) (f194 13) := ex194 10 (S r194 14 1) (by decide +kernel) q684
lemma q685: Q (S r194 15 3) (f194 13) := by decide +kernel
def q687: List St := E (D r194 18) true 68719476735 m194 g194 12
lemma q688: Q (T q687 12) (f194 12) := by decide +kernel
def q690: List St := E (S q687 12 1) true 68719476735 m194 g194 11
lemma q691: Q (T q690 5) (f194 11) := by decide +kernel
lemma q692: Q (D q690 5) (f194 11) := by decide +kernel
lemma q693: Q q690 (f194 11) := qa 5 q691 q692
lemma q689: Q (S q687 12 1) (f194 12) := ex194 9 (S q687 12 1) (by decide +kernel) q693
lemma q694: Q (D q687 13) (f194 12) := by decide +kernel
lemma q695: Q q687 (f194 12) := qa 12 q688 (qb 12 1 q689 q694)
lemma q686: Q (D r194 18) (f194 13) := ex194 10 (D r194 18) (by decide +kernel) q695
lemma q696: Q r194 (f194 13) := qa 2 q213 (qb 2 1 q214 (qb 3 1 q233 (qb 4 1 q242 (qb 5 1 q273 (qb 6 1 q295 (qb 7 1 q458 (qb 8 1 q471 (qb 9 5 q678 (qb 14 1 q679 (qb 15 3 q685 q686))))))))))
lemma main_refute : SubR CELL_FULL 13 := pSub c194 (ball_cons s180 (ball_cons s192 (ball_cons s193 (ball_cons s190 (ball_cons s166 (ball_cons s176 (ball_cons s162 (ball_cons s175 (ball_cons s168 (ball_cons s184 (ball_cons s155 (ball_cons s134 (ball_cons s138 (ball_cons s139 (ball_cons s153 (ball_cons s154 (ball_cons s133 (ball_cons s55 (ball_cons s69 (ball_cons s70 (ball_cons s82 (ball_cons s92 (ball_cons s96 (ball_cons s97 (ball_cons s101 (ball_cons s164 (ball_cons s182 (ball_cons s173 (ball_cons s177 (ball_cons s181 (ball_cons s171 (ball_cons s130 (ball_cons s136 (ball_cons s137 (ball_cons s145 (ball_cons s146 (ball_cons s149 (ball_cons s158 (ball_cons s104 (ball_cons s129 (ball_cons s148 (ball_cons s160 (ball_cons s117 (ball_cons s106 (ball_cons s120 (ball_cons s115 (ball_cons s124 (ball_cons s126 (ball_cons s144 (ball_cons s147 (ball_cons s156 (ball_cons s108 (ball_cons s112 (ball_cons s132 (ball_cons s141 (ball_cons s72 (ball_cons s77 (ball_cons s79 (ball_cons s91 (ball_cons s100 (ball_cons s102 (ball_cons s187 (ball_cons s189 (ball_cons s188 (ball_cons s191 ball_nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) (rootChecked rc194 q696)
end Checks
theorem refute_core (C : Circuit) (hF : ∀ g ∈ C.gates, okGateN g) (hs : C.size ≤ 13)
    (hrep : PEqualNP.Represents.Represents (fun (u : Fin 6) (v : Fin 6) => (6075089166 : ℕ).testBit (6 * u.val + v.val)) C) : False := by
  have hinv : ∀ i, inAvailM CELL_FULL (avMOf INP_ALL CELL_FULL) (beh X_FULL i) := by
    intro i; by_cases h : i < 12
    · have hm := List.all_eq_true.mp hINP_cov i (List.mem_range.mpr h)
      simp only [Bool.or_eq_true, Nat.beq_eq, List.contains_iff_mem] at hm
      rcases hm with (h0 | h1) | hmem
      · exact Or.inl h0
      · exact Or.inr (Or.inl h1)
      · by_cases hx0 : beh X_FULL i = 0
        · exact Or.inl hx0
        · by_cases hx1 : beh X_FULL i = CELL_FULL
          · exact Or.inr (Or.inl hx1)
          · obtain ⟨u, hu, heq⟩ := List.mem_map.mp hmem
            exact Or.inr (Or.inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hu, heq⟩), hx0, hx1⟩))
    · exact Or.inl (beh_beyond hX_wlen (Nat.le_of_not_lt h))
  have hfin : beh (stepAll C.gates X_FULL) C.output = TARGET_FULL := by
    rw [← hGOAL_eq, beh, stepAll_eq, List.map_map]
    congr 1; unfold X_FULL; rw [List.map_map]
    apply List.map_congr_left; intro p _; exact hrep p.1 p.2
  have hb := buildT_mono_k (buildT_mono_t (to_buildM hCELL C.gates hF hTARGET_proper.1 hTARGET_proper.2.1 12 X_FULL (avMOf INP_ALL CELL_FULL) hX_wlen hX_len hinv C.output hfin) (show C.gates.length ≤ 13 from hs)) (show C.gates.length ≤ 13 from hs)
  rw [← hTARGET_proper.2.2] at hb
  exact main_refute hb
end PEqualNP.Outside.V_meta_125326__k14_aux

namespace PEqualNP.Outside.V_meta_125326__k14.Wit
open PEqualNP.CircuitLowerBounds
def wit : Circuit :=
  ⟨[⟨.or, [8, 4]⟩,
    ⟨.or, [7, 1]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [12, 2]⟩,
    ⟨.or, [15, 0]⟩,
    ⟨.or, [16, 6]⟩,
    ⟨.or, [11, 14]⟩,
    ⟨.and, [18, 15]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.or, [9, 19]⟩,
    ⟨.or, [5, 21]⟩,
    ⟨.and, [22, 17]⟩,
    ⟨.and, [20, 13]⟩,
    ⟨.or, [24, 23]⟩], 25⟩
lemma legal : PEqualNP.MetaComplexity.FanInTwo wit := by
  simp [PEqualNP.MetaComplexity.FanInTwo, wit]
lemma earlier : PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 wit := by decide
end PEqualNP.Outside.V_meta_125326__k14.Wit

open PEqualNP.Outside.V_meta_125326__k14.Wit in
theorem PEqualNP.Outside.V_meta_125326__k14 : (
(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6075089166 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 6075089166 (6 * i.val + j.val)) C →
  14 ≤ C.size)
) := by
  refine ⟨⟨wit, legal, earlier, by decide, by decide +kernel⟩, ?_⟩
  intro C hf _ hr
  by_contra hlt
  exact PEqualNP.Outside.V_meta_125326__k14_aux.refute_core C (fun g hg => ⟨(hf g hg).1, (hf g hg).2⟩) (by omega) hr
