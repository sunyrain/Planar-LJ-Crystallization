# 二维 Lennard–Jones 单晶选择的 Lean 证明

**2026 年 12 月 20 日**　[第 4 版](https://doi.org/10.5281/zenodo.25434874) · [核验记录](https://zenodo.org/records/25434874/files/Selection-audit.txt?download=1) · [论文](../Planar-LJ-Crystallization.pdf) · [原实数目标](../lean/RealProofs/RealSelection.lean#L67) · [主定理](SignTheorem.lean#L38) · [复核脚本](verify_selection.py)

## 1　已经证明的命题

[real_target](SignSelection.lean#L41) 的类型是原来的 `RealTarget`，没有外部参数。程序在实数模型中构造体能数据 $B$、表面张力与面积 $S$ 以及各粒子数的最小能量 $F$。每个 [minimum](../lean/RealProofs/LJ/Model.lean#L100) 都包含一个达到最小值的构型。[single_crystal](SignSelection.lean#L21) 对任意满足同样定义的 $B,S,F$ 成立。

[RealConclusions](../lean/RealProofs/RealSelection.lean#L36) 先确认 $A=|W|$，然后给出

$$
F_N=Ne_*+2\sqrt{Ab}\sqrt N+o(\sqrt N),\qquad b=\sqrt3/2 .
$$

整团点集到旋转、平移后的 $\sqrt{b/A}\,W$ 的 Hausdorff 距离下确界趋于零。任取一条极小构型序列的任一子列，都能再取子列，选取平移 $p_j$ 和一个固定旋转 $u$，使以下结论在同一坐标 $x/\sqrt{N_j}-p_j$ 下成立。

| 量 | 极限或约束 |
| --- | --- |
| 全部原子 | 整个点集按 Hausdorff 距离趋于 $K=\sqrt{b/A}\,uW$ |
| 每点权重 $1/N_j$ 的经验测度 | 对所有有界连续函数，弱收敛到 $b^{-1}\mathbf 1_K\,dx$ |
| 好三角形上的复六次方标记 | 强 $L^1$ 收敛到 $u^6\mathbf 1_K$ |
| 每点局部过剩能乘 $\varepsilon_j=N_j^{-1/2}$ | 对每个固定的 Lipschitz 函数收敛到 $\Pi=h_W(u^{-1}\nu_K)\ell$，其中 $\ell=\lvert D\mathbf1_K\rvert$ |
| 每个不完整星形权重 $\varepsilon_j$ 的计数 | 任意进一步子列有收敛子列，任一有限极限 $\Lambda$ 都满足 $\tfrac{50}{51}\ell\le\Lambda\le325.460939167296\,\Pi$ |

前三行的同步由 [RealConclusions](../lean/RealProofs/RealSelection.lean#L43) 给出。[JointLebesgue](../lean/RealProofs/JointLebesgue.lean#L75) 同时记录经验测度和标记，Hausdorff 收敛在外层与它共用同一组平移和旋转。后两行和式 (28) 的所有半径圆盘界见 [incomplete_stars](SignTheorem.lean#L26)。[DensityLaw](CapCountComplete.lean#L20) 对**任意已经对齐的序列**先固定周长和法向，再同时处理所有子列的极限。原始点集和原始尺度始终保留。[计数极限](CapCountEdit.lean#L32) 用紧支撑连续函数测试。极限无原子，在晶体边界之外质量为零。这里既不要求也不推出 $\Lambda$ 唯一。

### 三组前提如何闭合

| 原 [selection_three](../lean/RealProofs/SelectionThree.lean#L11) 的输入 | 当前证明 |
| --- | --- |
| 比较核 | [comparison](SignFinal.lean#L45) 从 $B$ 的正确性构造具体核。有限逆、无穷解、节点、符号、变换与正性全部进入证明 |
| 有限多边形恢复 | [polygon_recovery](RecRecovery.lean#L87) 填入原 [PolygonTests18](../lean/RealProofs/LJ/Allocation.lean#L15)，[recovery_upper](RecRecovery.lean#L102) 给出式 (21) |
| 极限场、下界与等号 | [full_layers](SignSelection.lean#L15) 合并离散局部化、连续场比较与刚性。[profiles_available](SignSelection.lean#L28) 再推出原接口 |

主证明直接从处理后的构型取得紧性、边界下界和等号情形，再回到原始构型。[原剖面条件与极限结论的等价性](SignConsequences.lean#L74) 只在最后用于恢复旧接口。依赖方向是先证单晶选择，后证旧剖面条件，避免循环。

下面这段 Lean 代码可以直接检验原来的三组输入是否全部匹配。它只用于复核，主证明从 [real_target](SignSelection.lean#L41) 直接得到。第一个匿名函数填入比较核，第二个填入多边形恢复，第三个填入已经导出的剖面条件。

```lean
import SignTheorem

open PlanarLJ.Spectral.Interpolation

theorem replayOriginal : PlanarLJ.RealCheck.RealTarget :=
  PlanarLJ.RealCheck.selection_three
    (fun _ hb => comparison hb)
    (fun _ hb _ _ hs => PlanarLJ.Recovery.polygon_recovery hb hs)
    (fun _ hb _ _ hm _ hs => profiles_available hb hs hm)

#print axioms replayOriginal
```

复核输出只列出 `propext`、`Classical.choice` 和 `Quot.sound`。这里函数形参中的下划线表示函数体无须直接引用该参数。

## 2　比较核的具体插值解

### 2.1　行方程与实际函数

[节点](InterpSites.lean) 由模 36 的十五个剩余类规定。每侧前十个可调节点是 $1,3,4,7,9,12,13,16,19,21$。每个有两列，对应值和校正斜率。无限尾从 $n=25$ 起编号，未命中剩余类的槽位显式取零。两侧共用同一套行泛函。写 $P(n+x)=Q_n x^2(1+D_n x+O(x^2))$。对于函数 $L$，令 $Z(s)=e^{\pi vs}L(s)$。在有限节点取 $v=\tau=0.54$，在尾节点取 $v=\sigma=0.34$。行泛函为

$$
\mathcal J_n L=Q_n^{-1}\bigl(Z(n),Z'(n)-D_nZ(n)\bigr).
$$

[actual](InterpMatrix.lean#L44) 用同一组有限系数和尾系数构造两侧的实际基底。[fits_iff](InterpMatrix.lean#L111) 将块方程与逐节点的函数值、导数和非活跃槽位条件双向等价。在第一层，未加权目标加上常数 $D/(12d_0)$，故未加权导数不变。加权后的两行同时增加 $e^{\pi\tau}D(1,\pi\tau-D_1)/(12d_0 Q_1)$。[Fits.vanish](InterpContacts.lean#L15) 证明未加权残差和一阶导数为零。[Fits.contacts](InterpContacts.lean#L53) 换用统一权重 $e^{\pi\sigma s}$，得到直接侧第一层的偏移接触、较远各节点的双接触和对偶侧全部正节点的双零点。原点另由缩放恒等式确定。

### 2.2　同一个残差估计

有限部分是两个 $20\times20$ 矩阵 $M_\pm=I\pm T_0$。把两侧相加、相减后分别求逆。给定候选逆 $N$，Lean 对**实际的**矩阵核对 $\|I-NM\|_1\le10^{-5}$ 和 $\|N\|_1\le(1-10^{-5})L$。恒等式 $x=NMx+(I-NM)x$ 给出单射性，有限维推出可逆，并控制逆的范数。

- [finite_inverse](NumInverse.lean#L59) 给出 $L_+=16.16$ 和 $L_-=3.89$。两侧取最大范数，联立解的误差放大因子至多 $20.05$。
- 有限试算向量 $\widetilde x$ 的残差至多 $2\cdot10^{-8}$。对波系数再乘一个矩阵 $W$ 时，保留 $WN$ 以减少损失，直接用 $\|Wx\|\le(\|WN\|+\eta L\|W\|)\|Mx\|$，其中 $\eta=10^{-5}$。
- [NumVariation](NumVariation.lean) 按列控制无限矩阵。尾系数到有限行的算子范数至多 $376$，到尾行至多 $2.5\cdot10^{-8}$。快列的重复节点、对侧的变换列、固定列和右端分别计入 [certified](InterpExact.lean#L17)。

给定尾 $w$，先解有限块得到 $x(w)$，再把尾方程写成 $w=\Phi(w)$。[稳定性估计](InterpSystem.lean) 与 [唯一性](InterpSolve.lean#L39) 在两个 $\ell^1$ 空间的乘积上给出收缩。将 [Blocks](SpecContraction.lean#L15) 的两条差分估计直接合并，所得上界为

$$
2.5\cdot10^{-8}+(2.45\cdot10^{-10}+7\cdot10^{-15})\,20.05\cdot376
=1.8720587716\cdot10^{-6}.
$$

Lean 证明采用向上舍入的 $1.873\cdot10^{-6}$。[exact_errors](InterpExact.lean#L46) 对唯一解给出

$$
\|w_*\|<5\cdot10^{-10},\quad
\|x(w_*)-x(0)\|<3.77\cdot10^{-6},\quad
\|x(w_*)-\widetilde x\|<4.171\cdot10^{-6}.
$$

[interpolation](InterpExact.lean#L33) 的唯一性限于指定的基底、归一化和系数空间。[exact_system、exact_rows、exact_contacts](InterpExact.lean#L36) 指向同一个解。近似向量只用来控制误差。

### 2.3　从具体基底到变换对

[Kernel](GaussKernel.lean#L46) 只含两组 [Basis](GaussBasis.lean#L40) 数据，系数吸收了 $12d_0$。每组指定快速列的系数、慢速 $P$ 的系数、尾节点和两条绝对可和的实数序列。基底允许同一节点重复出现，也允许补零。原稿中指定的有限支撑、尾节点枚举、固定列和 $\pm\gamma$ 由插值解固定。以下结论对全部这样的输入成立。

1. [principal_spectrum](GaussPoly.lean#L96) 直接展开十五个正弦因子，再按频率合并，得到 $j/18$ 的 31 个可能频率。去掉一个因子并乘 $4\kappa^2$ 或 $2\kappa\sin(2\kappa(s-a))$ 得到[两类快速列](GaussFast.lean#L21)。[InterpDFT](InterpDFT.lean) 用 31 点半格的正交性恢复实际系数。[NumGrid](NumGrid.lean) 与 [NumWaves](NumWaves.lean) 逐项验证 23 列的候选区间包含这些系数。
2. [cancellations](GaussNodes.lean) 从 $P(n)=P'(n)=0$ 推出两项矩消去。令 $x=s-n$、$q=\mathrm i\pi t$，在 $0<u\le1$ 积分 $qe^{qux}$ 与 $q^2(1-u)e^{qux}$。乘 $x$ 和 $x^2$ 后直接取原函数。正负频率的证明相同，$x=0$ 时 [diff_at_node](GaussDiff.lean) 给出 $q,q^2/2$。合并后在节点外等于[原来的两个商](GaussNodes.lean#L56)，在节点处得到[一阶列为零和二阶列的有限和](GaussNodes.lean#L64)。
3. [Segment](GaussSeries.lean) 以常频率表示原子，以 $y=tu$ 表示连续频带。把计数测度与 $(0,1]$ 上的长度测度相乘，振幅的可积性由 [costs](GaussCoeffs.lean) 推出。[wave_sum](GaussBasis.lean#L65) 给出原级数，[transformed](GaussExplicit.lean#L44) 给出逐列变换后的绝对可和级数。[baseH_eq 与 baseV_eq](GaussExplicit.lean) 对小参数项保留同一个积分区间，对偶振幅为 $12d_0p_+(u)/u$。
4. 对 $\Re z>0$ 的 $e^{-\pi zs}$，取 $(A,z)\mapsto(A/(bz),1/(b^2z))$。[Admissible](GaussMass.lean) 使用 $|A|$ 和 $|A|/\Re z$ 两个可积量。若 $|z|\le C\Re z$，变换后第二项等于 $b|A||z|/\Re z$。这些条件对小参数和整个频带都成立。[real_transform](GaussReal.lean#L64) 用平面积分与正负频率的共轭关系得到实核的正变换。
5. [theta_dual](GaussTheta.lean#L92) 以两次一维复高斯求和证明三角格恒等式。中间项的模由两条可和的实高斯乘积控制。[heat_bound](GaussBound.lean) 给出 $1+1/(bc)$ 型上界，故可用同一对可积量交换晶格和与积分。[dilation](GaussPoisson.lean#L12) 对每个 $t>0$ 成立，[lattice_limit](GaussBox.lean#L29) 将无条件求和送回原有方框。
6. [Kernel.pair、decay、poisson](GaussKernel.lean#L63) 将 $G_0,U_1,\widehat U_2$ 相加，给出连续性、双侧可积性、傅里叶公式、Poisson 公式和 $|H(s)|s^3$ 的统一上界。小参数衰减只用 $d^3\int_0^1u^2e^{-du}\,du\le2$，紧频带使用共同的指数界。

### 2.4　从有理区间到全半轴

[actual_law](SignActual.lean#L41) 和 [actual_tracks](SignActual.lean#L21) 将函数、导数、节点及有限波近似的误差连接起来。矩积分写作 $A_p(t)=e^t M_{-p-2}(t)$。当 $p\le-2$ 时，从 $A_{-2}(t)=1/t$ 用 $tA_p+(p+2)A_{p+1}=1$ 向下递推。当 $p\ge-1$ 时，从区间 $[0,1]$ 反推正矩比值。指数用缩放、泰勒余项和反复平方包围。区间运算把端点舍入误差一并带入。

| 平方半径 $s$ | 所用证明 |
| --- | --- |
| $[1.31^2,14.5]$ | [直接侧](SignDirect.lean) 的 16 个展开中心 |
| $[0.02,14.5]$ | [对偶侧](SignFourier.lean) 的 21 个展开中心 |
| $[14.5,\infty)$ | [72 个整数比较](SpecBarrier.lean) 控制一周期内主因子，[远场导数](SignProofFar.lean) 控制余项 |
| $[0.855^2,1.31^2]$ | [短程曲率](SignBend.lean) 使用 3 个中心、$40+18+9$ 个子区间。两条支撑线同时给出主下界和交叠区的严格余量 |
| $[0,0.02]$ | [原点恒等式](SignProof.lean) 和[右侧斜率](SignZeros.lean) 给出加权谱下界 $e^{\pi\sigma s}T(s)\ge0.098s$ |

双零点附近核对整个邻域的二阶导数为正，从精确的值和导数积分得到符号。其余地方核对函数严格为正，闭区间覆盖包括切换端点。由此 [overlap_margin](SignFinal.lean#L52) 在整个 $0.855\le r\le1.31$ 给出

$$
g(r)+q(r/\sqrt 2)\ge\frac1{2000r^8}.
$$

在物理坐标下以 $s$ 表示距离平方，$d_0=-2e_*$，$H(s)=12d_0\mathcal K(s)$，$V_{\rm spec}(s)=12d_0T(s)$ 使用附录 A 的标量自变量。物理谱密度是 $W(s)=bV_{\rm spec}(b^2s)$。设 $t$ 是线性伸缩倍数的负二次方。所需的 [Poisson 恒等式](SpecOrigin.lean) 是将 $H(|p|^2/t)-tV_{\rm spec}(t|p|^2)$ 在原模型的晶格方框上求和，极限为零。只需在 $t=1$ 的邻域成立。

[origin_values](SpecOrigin.lean#L117) 用第一层六个单位向量、其余项的距离下界和体能定义得到

$$
0\le H(0)+d_0(t^6-2t^3)+6D-tV_{\rm spec}(0).
$$

在 $t=1$，非零节点的插值使等号成立。伸缩只取 $1$ 的邻域，对偶侧仅用 $s\ge1/2$ 的符号，已经由前两段证明。右侧多项式的导数在 $1$ 消失，故 $V_{\rm spec}(0)=0$ 且 $H(0)=d_0-6D$。随后才使用 $s$ 从零到 $0.02$ 的导数控制，不需要对整个格点和求导。

令 $\mathcal N$ 为前述模 36 的十五个剩余类中的正整数。[频谱零集和外部接触集](SignSharp.lean) 有精确描述。附录 A 的 $T(s)$ 在 $s\ge0$ 的零集是 $\{0\}\cup\mathcal N$，物理谱 $W$ 的零点再除以 $b^2$。在 $s\ge1.31^2$ 上，$g(\sqrt s)$ 的零集是 $\mathcal N\setminus\{1\}$。模 36 的节点严格多于实际壳层。例如 $40$ 是两侧接触点，但 $i^2+ij+j^2$ 不可能等于 $40$。由零集外的严格正性、连续性、傅里叶反演和缩放，[strict_positive](SignRigidity.lean#L14) 给出任意非零实权的严格正定性。[finite_gap](SignConsequences.lean#L44) 进一步用严格结合和体能下界推出每个非空无重复点构型都有 $\Delta>2+127/4608$。

### 2.5　独立复算

[原始 2,129 个区间](SpecRows.lean) 有 224 位和 320 位两份记录。[spec_data.py](spec_data.py) 可用 384 位 Arb 独立复算。[原区间接口](SpecBridge.lean#L25) 保留作交叉检查。主证明自行构造上述闭区间覆盖，不要求把这些旧区间的印刷得分作为函数界传进 Lean。[num_data.py](num_data.py) 产生候选整数，[NumData](NumData.lean) 的输入由核内运算逐项核对。附录 A.1 与 H.4 共用的高精度格点和另有[纯有理数复算](moment_audit.py)。Lean 所需的粗包络由 [NumBulk](NumBulk.lean) 独立给出。

## 3　有限多边形恢复

设 $P$ 是由有限个张力半平面 $x\cdot\nu\le c(\nu)$ 确定的有界外逼近，$V=|P|>0$。给定 $d>0$，[polygon_sample](RecRecovery.lean#L36) 给出 $H>0$，使所有充分大的实数 $T$ 都有有限样本 $Y$ 满足

$$
|b\,\#Y-VT^2|\le dT^2,\qquad \Delta(Y)\le(2V+d)T .
$$

样本的间距至少 $0.855$，在 $(T-H)P$ 内与原晶格完全一致，且包含于 $(T+H)P$。[边界带](RecCore.lean)的宽度可依赖 $P,d$。原 [PolygonTests18](../lean/RealProofs/LJ/Allocation.lean#L15) 只要求无重复及上述两项数值界。[polygon_recovery](RecRecovery.lean#L87) 直接证明这个原命题。原先探索的 [Mosaic](CapMosaic.lean#L35) 还要求一套逐边分解，现有证明不再调用它。

**先选胞元。** [Surface.correct](../lean/RealProofs/LJ/Model.lean#L159) 已含 Wulff 体的正面积。选其中一个非零点，六重对称就给出[统一正内半径](RecRecovery.lean#L14)，无需先引入比较核。给定 $\varepsilon>0$ 和整数 $J$，各法向分别按下极限[选胞元](RecLayout.lean)，记边长为 $l$，$m=\lfloor l^{1/3}\rfloor\ge J+20$，最大边长为 $L$。使截断胞元费用加上 $C(l^2m^{-4}+m^2)$ 仍不超过 $(1+\varepsilon)lc(\nu)$。这里 $C$ 独立于胞元，各法向无需共用长度。

**向外取整。** 在 $x\cdot\nu=Tc(\nu)$ 上取步长 $l+4m$。先向外移 3，再[取晶格点](RecBoxes.lean)，实际切线比原切线靠外 1 至 5，切向误差至多 2。其余约束的余量都至少为 $4L$ 时才保留这个中心。加宽 $m$ 的方框互不相交。[框内](RecPanel.lean)按孤立胞元计算，[保留点](RecHoles.lean)按原晶格样本计算。跨框的新增伙伴距离至少为 1，只会降低费用。保留点一侧，外移确保框内边带没有删去原点位。将缺失项按被删点求和，只有远尾 $O(l^2m^{-4})$。框内一侧除远尾外，近处缺失只能影响两端的 $O(m^2)$ 个点。

**无需判定活跃边。** 对每个保留胞元，取以原切向坐标为中心、长 $l$、法向区间为 $((T-1)c(\nu),Tc(\nu)]$ 的矩形。它位于加宽后的方框，又满足所有其他约束。各矩形互不相交且位于 $TP\setminus(T-1)P$，所以[面积估计](RecBelt.lean#L38)给出

$$
\sum_{\text{保留胞元}}l c(\nu)\le (2T-1)V.
$$

冗余约束也适用。原样本由[半开矩形铺砌](RecTiles.lean)计数，误差为 $O_P(T)$。固定胞元后，[改动数](RecCount.lean)也至多为 $O_{P,L}(T)$。[浅层保留点](RecShallow.lean)在端部，或落在[两条约束线的相邻区域](RecCorners.lean)，后者在固定 $L$ 时只有 $O_{P,L}(1)$ 个点。对[深层](RecLayers.lean)按单位距离分层求和。[合并](RecEstimate.lean)得到

$$
\Delta(Y)\le 2(1+\varepsilon)VT+C_PT/(J+1)+C_{P,L}.
$$

先取 $\varepsilon=d/(6V)$，再定 $J$，再选胞元，最后增大 $T$。式 (21) 沿用原来的[从下方补足粒子数](../lean/RealProofs/LJ/Allocation.lean)论证。第 5.3 节对一般简单多边形及标号收敛的证明仍在纸上。按缺失伙伴求和并逐层计算空隙，还可将每胞元局部误差改进到 $O(l^{2/5})$，深层和顶点项另计。Lean 使用已足够的 $O(l^{2/3})$ 界。

上下界共用胞元定义。上界允许沿子列选取胞元。[长胞元下界](CapWindows.lean#L30) 则对所有充分长的胞元同时成立。将替换方框边长降至内框边长时用到张力正下界，不能对可为负的单点能量直接缩短区间。

## 4　从实际粒子取得极限场

### 4.1　剖分、面积与紧性

[mesh_exists](CapFanMesh.lean#L75) 给出有限剖分。[Confined.family](CapFanFamily.lean#L9) 将它用于经分离处理的序列。共圆时，长边上的奇通量按所有空外接圆三角形共同确定，见 [CapEars](CapEars.lean)。好面的三个边长都在 $[0.98,1.02]$，它们在所需分离下与对角线选择无关。

沿有向三边 $x+y+z=0$ 定义 $S=xy+yz+zx$，$d_v=|v|^2-1$。同一个恒等式

$$
2|S|^2=3\sum_vd_v^2-\left(\sum_vd_v\right)^2
$$

既给出六次方标记的误差，也给出沿相邻键转过 $60^\circ$ 时的向量误差。后一项来自 $(v-wu)(v-\overline w u)=-S$，其中 $w=e^{i\pi/3}$，$u,v$ 是同一顶点处按逆时针排列的两条射线。这样固定窗口内的路径误差和局部拟合使用同一份形变估计。

[拟合协向量](CapStokes.lean#L24) 的旋度受总过剩能控制，拟合误差的 $L^2$ 范数趋零。[紧性](CapTagLimit.lean) 通过截断的径向测试场控制不同尺度的光滑化差，取得六次方标记的强收敛。对 [极限面积](CapMassLimit.lean#L17) 的证明在识别 Wulff 体前完成。用 [CapPushSurface](CapPushSurface.lean) 和 [CapPushInside](CapPushInside.lean) 分离外缘跳跃及密度一部分，建立分布导数的秩一分解、内部变差和迹。[Continuum.extract](CapField.lean#L17) 将所需结论放在同一条子列上。

### 4.2　内外界共用一族测试

令 $m_i$ 为取值在 $[0,1]$ 的有限个 Lipschitz 截断，每点至多一个非零。取

$$
\chi=1-\sum_i m_i,\qquad w_i=1-(1-m_i)^2,\qquad \chi^2+\sum_i w_i=1.
$$

[精确拆分](CapWindows.lean#L114) 在每个有限构型上成立，即使单点能量有正有负。令 $R_\varepsilon(\chi)=T_\varepsilon(\chi^2)-L_\varepsilon(\chi^2)$，使用原文式 (10) 的记号。对剩余部分只用一次 [核行估计](CapLocal.lean)，得到

$$
\varepsilon\Delta=\sum_i T_\varepsilon(w_i)+R_\varepsilon(\chi)+L_\varepsilon(\chi^2),
\qquad L_\varepsilon(\chi^2)\ge -192 C_H\,\mathrm{Lip}(\chi)^2\varepsilon^3\#Y.
$$

$C_H$ 满足 $s^3|H(s)|\le C_H$。有限改动不增加点数，也不增加过剩能量。取改动前的 $\varepsilon=N^{-1/2}$，[prepared_bounds](CapProof.lean#L18) 保证上式误差消失，且改动后的总费用上极限不超过原能量极限 $e$。

[有限通量](CapFluxChecks.lean) 保留 $C_f=26/9$。[面到顶点的转移](CapPushStokes.lean#L84) 对内部给出 $a=1/(2C_f)=9/52$。[窗口覆盖](CapRim.lean) 从强收敛及半平面迹取得匹配窗口，用方环拼接互不相关的晶格平移。先选紧集和允许误差，再固定窗口族，最后令粒子数趋于无穷。[Boundary.balance](CapThreshold.lean#L71) 因而可以把外缘费用与互补权重支付的内部费用相加。

权重 $1-(1-m)^2$ 要求对层半径做加权平均。只用均匀平均的最终不等式并不充分，例如 $1-2s$ 在 $[0,1]$ 上的均匀平均为零，在密度 $2s$ 下为 $-1/3$。这里先对每个窗口完成拼接，再对误差平均。[迹到边界](CapTraceBoundary.lean#L54) 通过有限族互不相交的放大方框从下逼近外缘费用。正文的改进估计还把失败方框的开销按边长计算。

结合 [ground_field](SignField.lean#L16)，对选定能量极限 $e$ 有

$$
P+\tfrac9{52}T\le e,\qquad \tfrac9{52}|Dz|(\mathbb R^2)\le e .
$$

其中 $P$ 只收取外缘费用，$T$ 只计密度一部分的变差。第二个不等式单独成立，不能把它整个再加到 $P$ 上。

### 4.3　由几何比较得到刚性

[附录 I](../source/main.tex#L4324) 使用三角重排。把有界可测源集按面积分成六块，同一分割供所有旋转共用。先按竖向累积分布匹配到目标高度，再在该行匹配横向秩。[一维变换](CapQuantSpeed.lean) 在目标截面趋零时仍给出竖向速度的积分恒等式。两个对角导数在源集上分别是 $v$ 和 $\rho^2/v$，其中 $\rho^2=A/|\Omega|$。保留差额

$$
v+\rho^2/v=2\rho+(v-\rho)^2/v
$$

既给出散度下界，也保留等号信息。[切口拼接](CapKnotSplice.lean#L44) 的法向跳跃非负。

[转动速度](CapSpeed.lean#L51) 至多为 $16M/27$，[总位移](CapTravelCost.lean) 至多为 $M/5$。设 $t$ 为物理错角的三倍，则两界在 $t=81/80$ 相交。[弦长换算](CapTravelPrice.lean) 用 $\sin(81/80)>106/125$，得出标签的 Lipschitz 常数 $25M/212$。[场的构造](CapTravel.lean#L54) 与 [BV 测试](CapCalSupply.lean) 遂给出

$$
2\sqrt{A|\Omega|}\le P+\frac{25M}{212}T,\qquad
\frac9{52}-\frac{25M}{212}>\frac1{8268}\quad(M<22/15).
$$

前一个结论只用六重体的几何性质，后一个数值余量用于本模型。Lean 实例由原来的 [半径界](../lean/RealProofs/DirectionalCap.lean#L104) 推出所需的不等式，正文用式 (20) 后的初等估计即可。

对于极小构型，恢复上界给出 $e\le 2\sqrt{Ab}$，面积结论给出 $|\Omega|=b$。由上面两条不等式，$e\ge 2\sqrt{Ab}+(9/52-25M/212)T$，故 $T=0$。即使真空隔开两个区域，仍能对标记坐标的均值做阈值切分。若两侧面积都正，分别构造场会与平方根的严格次可加性冲突。取向因而几乎处处相同。对单个目标，上面的速度差额消失，切分又排除了投影中的缺口。各方向的投影都由同一重心确定，[Optimum.equality](CapOptimum.lean#L31) 由支撑半平面和面积相等得到唯一的平移形状。

**锐常数的范围。** 取外接半径为一的正六边形，令扇区的两条边都经过顶点。在最上端的秩，转动 $h>0$ 后半径为 $\cos(\pi/6)/\cos(\pi/6-h)$。位移与标签弦长之比趋于 $1/(6\sqrt3)>1/12$。由连续性，在邻近的内部秩上也会超过 $1/12$。这个例子限制了此映射的逐点估计。任意多取向的锐界 $M/12$ 见[独立几何稿](../research/sharp/Sharp-Orientations.tex)。[LayerEstimate](CapLayers.lean#L57) 的余项为 $MT/12$，而原来的 [ProfileData](../lean/RealProofs/LJ/ProfileBridge.lean#L63) 用 $MT/10$。在填入这两个条件前均已证明 $T=0$，无须把一般锐界用作前提。

## 5　式 (28) 与式 (32)

[原始计数](CapCountEdit.lean#L29) 对每个不完整顶点赋权 $1/\sqrt N$。以所有合格三元组在该点的角度之和是否为 $2\pi$ 定义缺陷，可以把[有限圆盘估计](CapCountDisk.lean#L19) 推到分离至少 $1/2$。间距至少 $0.82$ 时，这与几何定义一致。在更小的间距下，三元组可能重叠。原点加上辐角为 $j\pi/6$ 的八个单位向量，$0\le j\le7$，就给出角度之和为 $2\pi$ 却有缺口的例子。精确极小构型的最短距离超过 $0.84$，所以 [raw_disk](CapCountDisk.lean#L67) 适用。

1. **下界**　投影到任意单位方向，取前半圈的势为 $1.02+a_x$，后半圈取零。该势及它与投影 $a_x$ 的差都沿角序单调。对扇区贡献求和，每点只留下一个回绕代价。结合[端点通量](CapBoundaryFlux.lean) 和[周长测试](CapCountWall.lean)，得到 $\ell\le1.02\Lambda$。
2. **上界**　[有向扇区](CapCharge.lean#L62) 从合格键出发且扇区坏时收取 $\gamma_B$。只有终边合格时收零，两边都不合格时按角度分摊。每个不完整星形至少支付 $\gamma_B$。取紧集之外的边界测试，[剩余量估计](CapCountBalance.lean#L19) 给出 $\gamma_B\Lambda(A)\le\Pi(A)+e-\Pi(\mathbb R^2)$。等号时最后两项抵消。
3. **局部能量**　[紧集上界](CapEnergyFloor.lean#L41) 适用于值域在 $[0,1]$ 的固定 Lipschitz 函数 $f$。取包含所有样本的紧集 $K_0$。把 $f$ 写成 $k$ 项 $\min(1,(kf-i)_+)/k$ 之和，$0\le i<k$。在样本点上，第 $i$ 项只可能在 $K_0\cap\{f\ge i/k\}$ 上非零。逐项使用上界，总误差至多为  $\Pi(\mathbb R^2)/k$。再用 $1-f$ 得到另一侧。[energy_limit](CapEnergyRamp.lean#L155) 允许任意固定的 Lipschitz 测试，无需假定原子能量的全变差一致有界。
4. **回到原样本**　若有 $k$ 次编辑，同一标记圆盘在原始和最终构型各含至多 16 点，故至多 $32k$ 个计数指示量改变。局部能量则按整行绝对和及配对对称性[控制编辑误差](CapEnergyEdit.lean#L19)，最后用 [energy_wall](CapEnergyWall.lean#L26) 和 [density](CapCountComplete.lean#L42) 统一到同一外法向和同一边界测度。

[局部能量收敛](CapEnergyWall.lean#L21) 允许有符号、无界的全局 Lipschitz 测试函数。若改为任意可测函数，取历次对齐样本点的可数并的指示函数，则每一项都测到该样本的全部缩放过剩能，而无原子的 $\Pi$ 给出零。

这里的 $\Pi$ 是 Lean 的 [wall](CapCountWall.lean#L23)。[外法向恒等式](CapBoundarySupport.lean) 通过分布导数表述周长。`DensityLaw` 内部量词的 $\mu$ 是承载标记梯度的测度，正文式 (32) 中的能量 $\mu$ 对应 `EnergyLaw` 的极限 $\Pi$。

## 6　整团收敛的有限估计

长度以平衡晶格间距为单位。设 $X$ 为自由平面问题的精确 $N$ 点极小构型，采用原实数项目中的体能参数、各粒子数的最小值及 [Comparison 比较核](../lean/RealProofs/LJ/Comparison.lean)。给定单位向量 $v$，选 $p,q\in X$ 与 $a\in\mathbb R$ 使 $p\cdot v\le a<q\cdot v$。令 $L=q\cdot v-a$。则

$$
k=\#\{x\in X:x\cdot v>a\}\ \ge\ (L/C)^2,\qquad
C=2+8\cdot10^{12}(C_{\rm up}+10^6).
$$

$C_{\rm up}$ 是原形式化中的 `upperC B`，与 $N$、方向和切线无关。这个常数只用于存在性。内侧原子 $p$ 保证切线确实切到构型的投影范围。若取消这个条件，固定有限构型，把切线向后任意远移，$k$ 不再增加而 $L$ 可以任意大。

**证明。** 写 $\Delta(Y)=E(Y)-e_*\#Y$。

1. [投影覆盖](CapCover.lean#L74)。对任意无重复点的有限集 $Y$，至多 $10^{12}\Delta(Y)$ 个长度 6 的半开区间可以覆盖它在 $v$ 上的投影。先对分离良好的构型做小剪切。每个点本身有空槽，或沿穿过它的扫描线可在投影距离 3 内找到空槽。空槽下界控制总数。逐步撤销有限改进时，至多给每次改动补一个区间，费用由能量下降支付。
2. [任意切线](CapCover.lean#L83)。精确极小性保证投影间隙至多为 2。对 $t\ge a$，记 $W_t=\{x\in X:x\cdot v>t\}$。给上述区间补上间隙可得 $q\cdot v\le t+8\cdot10^{12}\Delta(W_t)$。比较另一侧与相应粒子数的最小能，再用增加粒子的上界，得到 $\Delta(W_t)\le C_{\rm up}\sqrt{k}-I_t$，其中 $I_t$ 是两侧的全相互作用。
3. [逐层相消](CapCuts.lean#L21)。令 $s_x=x\cdot v-a$，$\Phi_i=\sum_{x\in X}(1+\max(0,s_x-i))^{-1}$。在 $t=a+i+1$ 处切割。外侧原子的深度为 $u=s_x-i-1>0$，其在 $\Phi_{i+1}-\Phi_i$ 中的贡献恰为 $1/((1+u)(2+u))$。近处用整行能量下界，远处用分离及尾和估计，故 $-I_t\le10^6(\Phi_{i+1}-\Phi_i)$。内侧各项增量非负，且 $s_x\le0$ 的原子对总增量贡献为零。
4. 取 $m=\lceil\sqrt{k}\rceil$。把 $i=0,\ldots,m-1$ 的估计相加再除以 $m$。利用 $\Phi_m-\Phi_0\le k$ 和 $\sqrt k\le m\le2\sqrt k$ 即得 $L\le C\sqrt k$。这一步无需选择收敛子列。

### 有界能隙的扩展，纸面证明

[整合稿式 (5b)](../source/main.tex#L561) 用另一种统一估计。设 $g=E(X)-F_N\le G$，$J_X(t)$ 为切线两侧所有相互作用的绝对值之和。则

$$
\int_a^\infty\min(1,J_X(t))\,dt\le C_G\sqrt k .
$$

截断有两个用途。经过单位圆盘投影的切线只付投影长度。其余切线上，深度为 $u$ 的原子的绝对跨缝行和为 $O_G((1+u)^{-4})$，且该原子离某个外露圆心至多 $u+1$。积分后每个圆心负担的总量由二维可和的三次幂尾控制。因此任意子集 $Y$ 的全轴截断积分为 $O_G(\Delta(Y))$。

不能直接取 $Y=X$，否则只能得到全局的 $\sqrt N$。先在 $[a,a+\sqrt k]$ 中选一条 $J_X=O_G(\sqrt k)$ 的切线 $s$，得到 $\Delta(W_s)=O_G(\sqrt k)$。对 $a+2\sqrt k$ 以后的切线使用 $W_s$ 的全轴估计，遗漏的交互能积分仅为 $O_G(k^{-1/2})$。这里假设 $k\ge1$，空集情形显然。

若 $N\ge2$ 且 $g<B_N$，每个非平凡切分满足 $J_X(t)\ge B_N-g$。因为 $B_N\le-2e_*$，可取固定 $G=-2e_*$。因此

$$
\min(1,B_N-g)\,L\le C\sqrt k .
$$

精确极小构型有 $g=0$、$B_N\ge1$。当 $g$ 逼近 $B_N$ 时，估计退化，不能据此声称达到[推论 F.3a](../source/main.tex#L3484) 的精细临界尺度。该推论仍要追踪碎片大小。Lean 已核验的是精确极小情形的离散证明，尚未核验上述积分估计。

### 只用占据测度推出整团形状

[hausdorff_of_occupation](CapShape.lean#L169) 在上面的极小性、比较核和原表面张力定义下成立。沿任意递增子列 $n_j$，若同一组平移后的经验概率测度对所有有界连续测试函数弱收敛到 $b^{-1}\mathbf1_K\,dx$，其中 $K$ 是给定旋转和面积的 Wulff 体，则

$$
d_H\big(n_j^{-1/2} X_{n_j}-p_j,K\big)\longrightarrow0.
$$

内侧用有限球覆盖。每个球在晶体内都含有小正方形，故连续测试函数的积分严格为正，最终球中都有原子。外侧用一致分离。若某点离 $K$ 至少 $d>0$，可找到一个支撑方向，使它越过支撑线超过 $2r(d)$。把支撑线向外平移 $r(d)$。内侧已有原子，所以上面的估计给出至少 $n_j(r(d)/C)^2$ 个外侧原子。它们全离 $K$ 至少 $r(d)$，与一个固定连续距离截断函数的积分趋于零矛盾。这个函数与逐项改变的支撑方向无关。

因此可取空集作为旧 [VacuumSparse](CapShape.lean#L178) 的见证。取向场收敛仍用于识别单晶和给出联合极限，整团形状这一步单独使用占据测度即可。结论限于精确极小构型。附录 F 的远置单粒子反例有有界能隙，排除了直接推广到所有这类近极小构型的可能。

## 7　如何独立复核

从仓库根目录按[环境说明](../docs/README.md)准备 Python、Lean 4.24.0 和锁定的 Mathlib，再运行

```sh
python -B verify.py --selection
python -B verify.py --integrated
```

第一条命令在空的临时输出目录重编译 657 个本地模块，含这里的 508 个、原实数项目的 148 个及 `strict/formal/FrontExact.lean`。以 `--trust=0` 和警告视为错误的选项编译，对本目录及 FrontExact 的 2,815 条公开定理逐一核对公理依赖。允许的只有 `propext`、`Classical.choice`、`Quot.sound`。第二条命令复算数值记录及独立算术检查。原实数项目的历史复核保留原有的条件定理与日志。

本次形式化覆盖实数模型的主定理和上述补充结论。更一般的 `AbstractPaperTarget`、几何稿的任意场锐常数、对一般简单多边形的全部恢复结论、式 (5b) 的有界能隙推广以及稳定性附录中的全部细化，超出这条证明的范围。
