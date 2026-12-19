# 平面晶形的取向代价与边界匹配原理

[完整证明 · 16 页](output/pdf/Sharp-Orientations.pdf)　[TeX](Sharp-Orientations.tex)　[精确代数检查](check.py)

**邱江杰（Jiangjie Qiu）** · *Sharp orientation costs for planar crystals* · 2026 年 12 月 19 日 · [Zenodo 预印本第 1 版](https://doi.org/10.5281/zenodo.25407623) · [Reproduction guide](REPRODUCE.md)

新稿待独立审读。[已归档的第 3 版](https://doi.org/10.5281/zenodo.25403983)保留原文。下文的 $I$ 是几何代价，和修订稿附录 G 中由取向分布约束的粒子能差是两个量。

**六重对称的 $1/12$ 来自同一个通式。** 对每个整数 $n\ge6$，整个 $n$ 重旋转对称凸体类中 $MT$ 前的最优线性系数为 $\sin(\pi/n)/n$。这里 $n$ 是晶形的对称阶数，取向的个数没有限制。还可以让每条晶界都按自己的实际错角取最优统一价格。证明先对等面积凸体族建立一个充分判据，应用到旋转晶形时才需要对称性。

| 已知的信息 | 可以用的结论 | 推导位置 |
|---|---|---|
| 只有 $n\ge6$ 重旋转对称和外接半径 $M$ | 全类逐角最优价格 $M[\cos(\pi/n-\beta)-\cos(\pi/n)]$，奇数阶也适用 | 定理 A，第 1、7–14 页 |
| 已知具体的上述晶形及界面法向 $\nu$ | 式 (23d) 的代价至多为统一价格，可在同一分区上使用。一般情形的最优性未确定 | 第 12–13 页 |
| 已知是同一个椭圆的旋转，半轴为 $M,m$ | 所有角度同时精确，单位长度收取 $(M-m)\sin\beta$ | 推论 C，第 2、6 页 |
| 若干种不同的等面积凸体 | 定理 B 给出边界参数满足式 (2)、(3)、(5) 时的充分条件，允许代价随法向变化 | 第 2–6、13 页 |

## 定理 A 的归一化

固定整数 $n\ge6$。设平面凸体 $W$ 绕原点旋转 $2\pi/n$ 后不变。面积为 $A$，外接、内切半径分别为 $M,m$。取向 $\alpha$ 的标签为 $z=e^{n\mathrm i\alpha}$，真空的标签为零。要求 $z$ 可积且有界变差。固体 $\Omega=\{|z|=1\}$ 面积 $V>0$。外缘能 $P_W$ 按固体内迹对应的旋转晶形的支撑函数积分，含孔洞边界。

设 $T=|Dz|(\Omega^{(1)})$ 为密度为一处的内部变差。内部跳跃集记作 $J$，非跳跃部分的变差为 $T_{\rm d}$。令 $a=\pi/n,\ b=\cos a,\ c=\sin a$，实际错角 $\beta\in[0,a]$ 取模 $2a$ 后的短角，每条晶界计一次，标签弦长为 $j=2\sin(n\beta/2)$。则

$$
\begin{aligned}
\kappa&=\frac{c}{n},\qquad d(\beta)=\cos(a-\beta)-b,\\
I&=\kappa T_{\rm d}+\int_J d(\beta)\,d\mathcal H^1,\\
2\sqrt{AV}&\le P_W+MI\le P_W+M\kappa T .
\end{aligned}
$$

- **为什么最优。** 在单位外接半径的正 $n$ 边形上切角，给新截面换上一层另一取向，节省与界长之比趋于 $d(\beta)$。用线性转动及康托阶梯分别替换这层跳跃，再令 $\beta\downarrow0$，得到绝对连续和康托两部分各自的最优系数。只有正 $n$ 边形需要用满统一线性系数。
- **等号。** 对上述两种代价，达到 $2\sqrt{AV}$ 都要求取向几乎处处相同，固体为该取向下平移、缩放的 Wulff 晶形。固定 $n$ 后，式 (24) 中 $I/\sqrt V$ 很小时的二次余量有最优量级，数值系数没有优化。
- **给定取向集合。** 只限制取向数 $k\ge2$ 时，两个取向仍可任意接近，其余取向可放入总周长任意小的小圆内。若预先指定集合 $\Gamma$，有至少两个可选标签，记不同标签间错角的下确界为 $\beta_\Gamma$。精确统一系数为 $K_\Gamma=d(\beta_\Gamma)/(2\sin(n\beta_\Gamma/2))$，在零处取连续值 $\kappa$。由式 (23a)，该商随正错角严格递减。
- **六重对称的特例。** 此时 $\kappa=1/12$。对 62 个等间隔标签，$\beta_\Gamma=\pi/186$。令 $r=\cos(5\pi/31)$，式 (23b) 给出 $K_\Gamma=1/[12+8(r+2b)(r-b)]$。[有理数检查](check.py)给出 $0.08214559637<K_\Gamma<0.08214559638$。

## 为什么两两比较能同时成立

任意一对的最优价，通常由只含这一对的构型检验。把每一对的最优价放进同一张晶界网，还要处理多条晶界在一点相交的情形。定理 B 把这一步归结为所有晶形边界能否共用一个参数。

令有限多个光滑正曲率凸体 $W_i(t)$ 都以原点为内点，并沿光滑路径变化，在每个时刻都有相同面积 $A(t)$。路径可以恒定，也可以趋向同一正面积凸体。沿每条边界取正向参数 $ds_i=(h_i-\dot h_i)\,d\ell>0$，共同周期自动等于 $C=2A-\dot A$。记同参数点为 $Y_i(s)$。若它们的法向角能沿参数连续提升到实轴、两两相差小于 $\pi$，且每个时刻都有

$$
\nu\cdot(Y_i(s)-Y_j(s))\le g_{ij}(\nu)\le h_i(\nu)+h_j(-\nu),
$$

就能对任意有限面积、有限周长分区用同一组连续非负代价 $g_{ij}(\nu)=g_{ji}(-\nu)$，其中 $g_{ii}=0$。这里 $\nu$ 从 $i$ 指向 $j$，$h_i$ 为支撑函数。按初始晶形计算的外缘能加上全部内部代价，至少是 $2\sqrt{A(0)V}$。

1. 假设存在反例。对多边形分区切去三角剖分的顶点，在每个剩余小区内允许一块凸集或空集，同时选择路径时刻，使带小正扰动的等周比最小。
2. 缩短一段接缝给出式 (11)。匹配条件迫使正向外圈跨缝时参数不增加。沿一条总转角为 $2\pi$ 的外圈，光滑段累计的参数增量至少是 $C$。
3. 在同一个极小点改变晶形，式 (9) 给出上界。式 (12) 两侧的同一个 $C$ 消去，和严格反例矛盾。凸化使用有向弦的次可加性，允许非中心对称晶形。
4. 用[多面体分区逼近定理](https://arxiv.org/pdf/2105.14530)处理有限标签。对一般圆周值场，随机平移同一个量化网格，可选一次使 $T$ 不增。再在原跳跃集上用两侧迹保留逐角收益。

**旋转晶形怎样找到参数。** 旧稿[附录 N](https://github.com/sunyrain/Planar-LJ-Crystallization/blob/85ed0b240cd290db72b8fc5f7319027cef2fb026/strict/source/sector.tex)中，只给等面积参数加常数，遇到 62 个等间隔标签可能失效。新证明把 $M$ 归一到一，令

$$
ds=\omega(|w|)\det(w,dw),\qquad
\omega(r)=\frac b{\sqrt{1+b^2-r^2}},\qquad
\dot\rho=\rho(1-\omega(\rho)).
$$

这里 $\rho$ 是随时间演化的径向函数。在正多边形的半边 $w=(b,\sin u)$ 上恰有 $ds=b^2\,du$。同参数顶点与旋转后对应点之间的距离恰好是圆周点到边的正交投影长度 $d(\beta)$，见第 8 页图。一般晶形先固定两个端点的径向坐标差，沿扇区同步移动，再对剩余角度只比较一条仿射不等式的两个端点。第 9–11 页的同一计算涵盖全部 $n\ge6$。

**椭圆为何更直接。** 对半轴 $M\ge m>0$ 的椭圆用 $z=e^{2\mathrm i\alpha}$，此处 $\beta\in[0,\pi/2]$。设椭圆是单位圆盘经正定对称矩阵 $B_i$ 的像。取恒定路径，所有边界可直接用 $Y_i(s)=B_i(\cos(s/(Mm)),\sin(s/(Mm)))$。两个旋转对应的矩阵差是两个秩一正交投影之差的 $M-m$ 倍。对任一单位法向 $\nu$，$|(B_i-B_j)\nu|$ 都等于 $(M-m)\sin\beta$。取 $B_j^{-1}B_i$ 的特征方向，支撑差恰好达到此值。于是多取向的最优界为

$$
2\sqrt{\pi MmV}\le P_W+\frac{M-m}{2}T .
$$

圆盘给出零代价。共轴但半轴不同的等面积椭圆族也有精确的逐对常数，取对应半轴差绝对值的最大值。这些特例没有推出一般低对称阶凸体的同类公式。

## 六重对称时的定量结果

回到 $n=6$，式 (24) 给出

$$
P_W+MI-2\sqrt{AV}\ge R_*=
MI\max\left\{\frac{(m/M)^2-3/4}{1000},\frac{I}{100000(I+\sqrt V)}\right\}.
$$

对 $T>0$，设实际外缘节省与最优系数相差 $\epsilon=1/12-(2\sqrt{AV}-P_W)/(MT)$。由式 (24) 及跳跃的二次收益，$\epsilon\to0$ 时有

$$
\frac{T}{\sqrt V}=O(\epsilon),\qquad
\frac{\int_J |z^+-z^-|^2\,d\mathcal H^1}{T}=O(\epsilon),\qquad
(m/M)^2-3/4=O(\epsilon).
$$

因此，任何固定正错角以上的晶界占总变差的比例必须趋零。把晶形的最远点对齐后，单位外接半径的晶形被夹在正六边形与它的 $1+O(\epsilon)$ 倍之间。这些是必要条件。

再设 $\delta=(P_W+MI-2\sqrt{AV})/(M\sqrt V)$。式 (24a) 用同一取向 $q$ 和对应的等面积 Wulff 晶形 $K$，同时控制取向和形状。这里 $\triangle$ 表示对称差。

$$
\frac{\|z-q\|_{L^2(\Omega)}}{\sqrt V}+
\left(\frac{|\Omega\triangle K|}{V}\right)^2\le C\sqrt{\delta}.
$$

由 $\delta\le\epsilon T/\sqrt V$，上述两项之和在逼近最优系数时为 $O(\epsilon)$。形状估计引用[Figalli、Maggi 和 Pratelli 定理 1.1](https://people.math.ethz.ch/~afigalli/papers-pdf/A-mass-transportation-approach-to-quantitative-isoperimetric-inequalities.pdf)。没有断言稳定性指数最优，也没有从面积差推出对孤立粒子的距离控制。

## 对二维 Lennard–Jones 模型的含义

几何不等式可替代[修订稿第 8 节](https://github.com/sunyrain/Planar-LJ-Crystallization/blob/85ed0b240cd290db72b8fc5f7319027cef2fb026/strict/source/main.tex)中式 (32) 的输入。原式 (32a) 的界面深度余量有独立证明，两组余量不能直接相加。这里仅使用 $n=6$。对其他阶数的结论只涉及连续几何。

在[修订稿式 (35)](https://github.com/sunyrain/Planar-LJ-Crystallization/blob/85ed0b240cd290db72b8fc5f7319027cef2fb026/strict/source/main.tex#L1612) 的有界宏观支撑及取向场 $L^1$ 收敛等假设下，沿用原子端的紧性、表面下界、恢复构造、[内部估计 (C3)](https://github.com/sunyrain/Planar-LJ-Crystallization/blob/85ed0b240cd290db72b8fc5f7319027cef2fb026/strict/source/strongflux.tex) 和[半径上界 H.3](https://github.com/sunyrain/Planar-LJ-Crystallization/blob/85ed0b240cd290db72b8fc5f7319027cef2fb026/strict/source/quantitative.tex)。具体地，在实现下极限的子列上，用 (C3) 加强式 (34) 第一行，再减去单晶竞争构型 (21) 给出的上界。这样无需先证明基态能量的完整展开。新稿式 (25) 给出

$$
\liminf_N\frac{E(X_N)-F_N}{\sqrt N}
\ge \frac9{52}T-M\mathcal I(z)+R_*
\ge 0.05354739\,T ,
$$

其中 $R_*$ 为式 (24) 右端。第一式按晶界分解，每单位长度的项为 $9\sin(3\beta)/26-Md(\beta)$。即使同时出现其他取向，$30^\circ$ 段仍可按超过 $0.15398680$ 计入。各段按第一式相加，不能再把它们叠加到最后一项上。

这是整团相对基态的渐近能差。微观晶界最优线张力、弛豫晶形的精确数值和可直接代入指定粒子数的误差界仍需另求。固定晶形的两取向最优价见[附录 J](https://github.com/sunyrain/Planar-LJ-Crystallization/blob/85ed0b240cd290db72b8fc5f7319027cef2fb026/strict/source/two.tex)，可以低于本稿的统一价格。

## 复核

几何论证是解析证明。用项目已有的 SymPy 1.14 运行下列第一条命令可复核 24 个代数或微分恒等式和 34 个有理数比较。第二条命令需 ReportLab 及含 Latin Modern、microtype、hyperref 的 pdfLaTeX，生成图和 PDF。两条命令均在本目录执行。

~~~sh
python -B check.py
python -B build.py
~~~

这些检查不覆盖变分、拓扑、BV 极限或离散粒子模型。旧稿的 Lean 复核范围见[证明索引](https://github.com/sunyrain/Planar-LJ-Crystallization/blob/85ed0b240cd290db72b8fc5f7319027cef2fb026/strict/PROOFS.md)及[附录 K](https://github.com/sunyrain/Planar-LJ-Crystallization/blob/85ed0b240cd290db72b8fc5f7319027cef2fb026/strict/source/formal-inputs.tex)。本稿没有声称已完成端到端形式化或独立同行评审。OpenAI Codex 协助推导、复核与整理。沿用 [CC BY 4.0](https://github.com/sunyrain/Planar-LJ-Crystallization/blob/85ed0b240cd290db72b8fc5f7319027cef2fb026/LICENSE)。
